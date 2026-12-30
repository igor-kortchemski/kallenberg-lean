/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticCalculus.IntegralReduction

/-! # Riesz representation in the reduced case

Riesz representation for the stochastic integral functional and the resulting martingale
identity and covariation formula in the reduced case.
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

set_option linter.style.haveILetI false in
/-- Riesz representation for the functional `ξ ↦ E ∫_0^n V d[M, N]` on `𝓜²`. -/
theorem reducedRiesz_exists
    (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ} (n : ℕ) {V : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hV : IsMartingaleIntegrand 𝓕 P M V)
    (hK : ∫⁻ ω, increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2)
      (covariation 𝓕 P M M) (n : ℝ≥0) ω ∂P < ∞) :
    ∃ I : ℝ≥0 → Ω → ℝ, ∃ η : Ω → ℝ,
      IsL2BoundedContinuousMartingale 𝓕 P I ∧
        (∀ᵐ ω ∂P, Tendsto (fun t ↦ I t ω) atTop (𝓝 (η ω))) ∧
        ∀ N C : ℝ≥0 → Ω → ℝ, IsL2BoundedContinuousMartingale 𝓕 P N →
          IsCovariation 𝓕 P M N C → ∀ ξ : Ω → ℝ,
            (∀ᵐ ω ∂P, Tendsto (fun t ↦ N t ω) atTop (𝓝 (ξ ω))) →
              ∫ ω, η ω * ξ ω ∂P = ∫ ω, finiteVariationIntegral V C (n : ℝ≥0) ω ∂P := by
  letI : CompleteSpace (continuousMartingaleL2 𝓕 P) :=
    (isClosed_and_completeSpace_continuousMartingaleL2 h𝓕).2
  let ℓ : continuousMartingaleL2 𝓕 P →L[ℝ] ℝ := reducedRieszContinuousLinearMap h𝓕 n hM hV hK
  let ξI : continuousMartingaleL2 𝓕 P :=
    (InnerProductSpace.toDual ℝ (continuousMartingaleL2 𝓕 P)).symm ℓ
  have hRiesz : ∀ (ξ : continuousMartingaleL2 𝓕 P),
      ⟪ξI, ξ⟫ = reducedRieszFunctional 𝓕 P M V n ξ := by
    intro ξ
    rw [InnerProductSpace.toDual_symm_apply]
    rfl
  let I : ℝ≥0 → Ω → ℝ := martingaleOfL2 𝓕 P ξI
  let η : Ω → ℝ := fun ω ↦ (ξI : Lp ℝ 2 P) ω
  have hspecI := martingaleOfL2_spec 𝓕 P ξI
  refine ⟨I, η, hspecI.1, hspecI.2.1, ?_⟩
  intro N C hN hC ξ hξ
  obtain ⟨hcorr1, -, -⟩ := continuousMartingaleL2_correspondence (𝓕 := 𝓕) (P := P)
  obtain ⟨ξLp, ⟨hξLp_mem, hξLp_lim⟩, -⟩ := hcorr1 N hN
  let ξE : continuousMartingaleL2 𝓕 P := ⟨ξLp, hξLp_mem⟩
  have hinner : ⟪ξI, ξE⟫ = ∫ ω, η ω * ξ ω ∂P := by
    rw [Submodule.coe_inner, L2.inner_def]
    have hξη : (fun ω ↦ (ξE : Lp ℝ 2 P) ω) =ᵐ[P] ξ := by
      filter_upwards [hξLp_lim, hξ] with ω h1 h2
      exact tendsto_nhds_unique h1 h2
    calc ∫ ω, ⟪(ξI : Lp ℝ 2 P) ω, (ξE : Lp ℝ 2 P) ω⟫ ∂P
        = ∫ ω, η ω * (ξE : Lp ℝ 2 P) ω ∂P := by
          apply integral_congr_ae
          filter_upwards with ω
          simp [η, mul_comm]
      _ = ∫ ω, η ω * ξ ω ∂P := by
          apply integral_congr_ae
          filter_upwards [hξη] with ω hω
          rw [hω]
  have hcov : Indistinguishable P (covOfL2 𝓕 P M ξE) C := by
    have hNcont := isL2BoundedContinuousMartingale_isContinuousLocalMartingale hN
    have h1 : Indistinguishable P (covOfL2 𝓕 P M ξE) (covariation 𝓕 P M N) :=
      covOfL2_congr_of_indistinguishable h𝓕 hM hN hξLp_lim
    have h2 : Indistinguishable P (covariation 𝓕 P M N) C :=
      isCovariation_unique h𝓕 hM hNcont
        (isCovariation_covariation h𝓕 hM hNcont).1 hC
    exact h1.trans h2
  have hval : reducedRieszFunctional 𝓕 P M V n ξE =
      ∫ ω, finiteVariationIntegral V C (n : ℝ≥0) ω ∂P := by
    rw [reducedRieszFunctional]
    apply integral_congr_ae
    filter_upwards [(finiteVariationIntegral_congr_of_indistinguishable hcov).mono fun ω h ↦ h (n : ℝ≥0)] with ω hω
    exact hω
  rw [← hinner, hRiesz, hval]

set_option linter.style.haveILetI false in
/-- In the reduced case, the Riesz identity implies that `I N - V · [M, N]` is a martingale for
every `N` in `𝓜²`. -/
theorem reduced_martingale_of_riesz
    (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ} (n : ℕ) {V : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hV : IsMartingaleIntegrand 𝓕 P M V)
    (hMstop : ∀ᵐ ω ∂P, ∀ t, M t ω = M (min t (n : ℝ≥0)) ω)
    (hK : ∫⁻ ω, increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2)
      (covariation 𝓕 P M M) (n : ℝ≥0) ω ∂P < ∞)
    {I : ℝ≥0 → Ω → ℝ} {η : Ω → ℝ} (hI : IsL2BoundedContinuousMartingale 𝓕 P I)
    (hIη : ∀ᵐ ω ∂P, Tendsto (fun t ↦ I t ω) atTop (𝓝 (η ω)))
    (hRiesz : ∀ N C : ℝ≥0 → Ω → ℝ, IsL2BoundedContinuousMartingale 𝓕 P N →
      IsCovariation 𝓕 P M N C → ∀ ξ : Ω → ℝ,
        (∀ᵐ ω ∂P, Tendsto (fun t ↦ N t ω) atTop (𝓝 (ξ ω))) →
          ∫ ω, η ω * ξ ω ∂P = ∫ ω, finiteVariationIntegral V C (n : ℝ≥0) ω ∂P) :
    ∀ N C : ℝ≥0 → Ω → ℝ, IsL2BoundedContinuousMartingale 𝓕 P N →
      IsCovariation 𝓕 P M N C →
        Martingale (fun t ω ↦ I t ω * N t ω - finiteVariationIntegral V C t ω) 𝓕 P := by
  intro N C hN hC
  let G : ℝ≥0 → Ω → ℝ := finiteVariationIntegral V C
  let F : ℝ≥0 → Ω → ℝ := fun t ω ↦ I t ω * N t ω - G t ω
  have hIcont : IsContinuousLocalMartingale 𝓕 P I :=
    isL2BoundedContinuousMartingale_isContinuousLocalMartingale hI
  have hNcont : IsContinuousLocalMartingale 𝓕 P N :=
    isL2BoundedContinuousMartingale_isContinuousLocalMartingale hN
  have hVint : IsVariationIntegrand 𝓕 P C V :=
    isVariationIntegrand_covariation h𝓕 hM hNcont hV hC
  have hCad : Adapted 𝓕 C :=
    (stronglyAdapted_of_isCovariation hM.stronglyAdapted hNcont.stronglyAdapted hC).adapted
  obtain ⟨hGad, hGcont, hG0, hGvar⟩ :=
    finiteVariationIntegral_adapted_continuous_zero_and_hasLocallyFiniteVariation h𝓕 hCad hC.continuous hC.hasLocallyFiniteVariation hVint
  obtain ⟨hcorr1, -, -⟩ := continuousMartingaleL2_correspondence (𝓕 := 𝓕) (P := P)
  obtain ⟨ξN, ⟨-, hξN_lim⟩, -⟩ := hcorr1 N hN
  have hINint (t : ℝ≥0) : Integrable (fun ω ↦ I t ω * N t ω) P :=
    isL2BoundedContinuousMartingale_integrable_mul hI hN t
  have hGint (t : ℝ≥0) : Integrable (G t) P :=
    integrable_finiteVariationIntegral_of_isL2BoundedContinuousMartingale_any h𝓕 n hM hV hMstop
      hN hC hξN_lim hK t
  have hFint (t : ℝ≥0) : Integrable (F t) P := (hINint t).sub (hGint t)
  have hFad : StronglyAdapted 𝓕 F :=
    (hI.martingale.stronglyAdapted.mul hN.martingale.stronglyAdapted).sub hGad.stronglyAdapted
  have hη_mem : MemLp η 2 P :=
    IsL2BoundedContinuousMartingale.memLp_of_ae_tendsto hI hIη
  have hηN_int (t : ℝ≥0) : Integrable (fun ω ↦ η ω * N t ω) P :=
    hη_mem.integrable_mul (isL2BoundedContinuousMartingale_memLp hN t)
  have htfae := martingale_tfae_integral_eq (𝓕 := 𝓕) (P := P) hFad hFint
  apply (htfae.out 3 1).mp
  intro σ τ hσ hτ hcardσ hcardτ
  have hΩ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  have hzero (ρ₀ : Ω → ℝ≥0) (hρ₀ : IsStoppingTime 𝓕 (fun ω ↦ (ρ₀ ω : WithTop ℝ≥0)))
      (hcard : (Set.range ρ₀).encard ≤ 2) :
      ∫ ω, F (ρ₀ ω) ω ∂P = 0 := by
    obtain ⟨s, t, hst, B, hB, hval⟩ := exists_two_valued_of_encard_le_two hΩ hρ₀ hcard
    have hBm : MeasurableSet B := 𝓕.le s B hB
    have hBc_t : MeasurableSet[𝓕 t] Bᶜ := (𝓕.mono hst B hB).compl
    let ρ : Ω → WithTop ℝ≥0 := fun ω ↦ (ρ₀ ω : WithTop ℝ≥0)
    have hρ : IsStoppingTime 𝓕 ρ := hρ₀
    let Nσ : Ω → ℝ := fun ω ↦ N (ρ₀ ω) ω
    let Nρ : ℝ≥0 → Ω → ℝ := stoppedProcess N ρ
    have hNρ : IsL2BoundedContinuousMartingale 𝓕 P Nρ :=
      isL2BoundedContinuousMartingale_stoppedProcess h𝓕 hN hρ
    have hρle : ∀ ω, ρ₀ ω ≤ t := by
      intro ω
      by_cases hω : ω ∈ B
      · rw [(hval ω).1 hω]; exact hst
      · rw [(hval ω).2 hω]
    have hNρ_lim : ∀ᵐ ω ∂P, Tendsto (fun u ↦ Nρ u ω) atTop (𝓝 (Nσ ω)) := by
      filter_upwards [] with ω
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop t] with u hu
      have hle : (ρ₀ ω : WithTop ℝ≥0) ≤ (u : WithTop ℝ≥0) :=
        WithTop.coe_le_coe.2 (le_trans (hρle ω) hu)
      have hmin : (min (u : WithTop ℝ≥0) (ρ ω)).untopA = ρ₀ ω := by
        rw [min_eq_right hle]
        rfl
      simp only [Nρ, Nσ, stoppedProcess]
      rw [hmin]
    have hCρ : IsCovariation 𝓕 P M Nρ (stoppedProcess C ρ) :=
      isCovariation_stopped_process_of_isCovariation h𝓕 hM hNcont hC hρ
    have hRieszρ := hRiesz Nρ (stoppedProcess C ρ) hNρ hCρ Nσ hNρ_lim
    have hCstop : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, C t ω = C (min t (n : ℝ≥0)) ω :=
      ae_const_after_of_isCovariation_stopped_left h𝓕 n hM hNcont hC hMstop
    have hCrc : ∀ᵐ ω ∂P, IsRightContinuous fun u ↦ C u ω :=
      hC.continuous.mono fun ω h => h.isRightContinuous
    have hconst := finiteVariationIntegral_const_after (V := V) n
      hC.hasLocallyFiniteVariation hCrc hCstop
    have hstep : ∀ᵐ ω ∂P,
        finiteVariationIntegral V (stoppedProcess C ρ) (n : ℝ≥0) ω = G (ρ₀ ω) ω := by
      filter_upwards [hC.hasLocallyFiniteVariation, hCrc, hconst] with ω hvar hrc hconstω
      have hstp := finiteVariationIntegral_stoppedProcess (A := C) (V := V) hvar hrc ρ (n : ℝ≥0)
      rw [hstp]
      have hmin : (min ((n : ℝ≥0) : WithTop ℝ≥0) (ρ ω)).untopA = min (n : ℝ≥0) (ρ₀ ω) := by
        change (min ((n : ℝ≥0) : WithTop ℝ≥0) ((ρ₀ ω : ℝ≥0) : WithTop ℝ≥0)).untopA = _
        exact untopA_min_coe (n : ℝ≥0) (ρ₀ ω)
      simp only [stoppedProcess, G, hmin]
      by_cases h : (n : ℝ≥0) ≤ ρ₀ ω
      · rw [min_eq_left h]
        exact (hconstω (ρ₀ ω) h).symm
      · rw [min_eq_right (le_of_not_ge h)]
    have hG_integral : ∫ ω, finiteVariationIntegral V (stoppedProcess C ρ) (n : ℝ≥0) ω ∂P =
        ∫ ω, G (ρ₀ ω) ω ∂P := integral_congr_ae hstep
    have hFsplit : ∫ ω, F (ρ₀ ω) ω ∂P =
        ∫ ω in B, F s ω ∂P + ∫ ω in Bᶜ, F t ω ∂P :=
      integral_comp_two_valued hB hval (hFint s) (hFint t)
    have hFB : ∫ ω in B, F s ω ∂P =
        ∫ ω in B, I s ω * N s ω ∂P - ∫ ω in B, G s ω ∂P := by
      change ∫ ω in B, (I s ω * N s ω - G s ω) ∂P = _
      exact integral_sub (hINint s).integrableOn (hGint s).integrableOn
    have hFBc : ∫ ω in Bᶜ, F t ω ∂P =
        ∫ ω in Bᶜ, I t ω * N t ω ∂P - ∫ ω in Bᶜ, G t ω ∂P := by
      change ∫ ω in Bᶜ, (I t ω * N t ω - G t ω) ∂P = _
      exact integral_sub (hINint t).integrableOn (hGint t).integrableOn
    have hsumIN : ∫ ω in B, I s ω * N s ω ∂P + ∫ ω in Bᶜ, I t ω * N t ω ∂P =
        ∫ ω, η ω * Nσ ω ∂P := by
      rw [integral_mul_condExp_eq_setIntegral hI hIη hN s hB,
          integral_mul_condExp_eq_setIntegral hI hIη hN t hBc_t]
      have hcomp : ∫ ω, η ω * N (ρ₀ ω) ω ∂P =
          ∫ ω in B, η ω * N s ω ∂P + ∫ ω in Bᶜ, η ω * N t ω ∂P :=
        integral_comp_two_valued (σ := ρ₀) (s := s) (t := t) (B := B)
          (f := fun u ω => η ω * N u ω) hB hval (hηN_int s) (hηN_int t)
      exact hcomp.symm
    have hsumG : ∫ ω in B, G s ω ∂P + ∫ ω in Bᶜ, G t ω ∂P =
        ∫ ω, G (ρ₀ ω) ω ∂P :=
      (integral_comp_two_valued (σ := ρ₀) (s := s) (t := t) (B := B)
        (f := G) hB hval (hGint s) (hGint t)).symm
    rw [hFsplit, hFB, hFBc]
    have hsum : (∫ ω in B, I s ω * N s ω ∂P - ∫ ω in B, G s ω ∂P) +
        (∫ ω in Bᶜ, I t ω * N t ω ∂P - ∫ ω in Bᶜ, G t ω ∂P) =
        (∫ ω in B, I s ω * N s ω ∂P + ∫ ω in Bᶜ, I t ω * N t ω ∂P) -
          (∫ ω in B, G s ω ∂P + ∫ ω in Bᶜ, G t ω ∂P) := by ring
    rw [hsum, hsumIN, hsumG, hRieszρ, hG_integral, sub_self]
  have hσ0 := hzero σ hσ hcardσ
  have hτ0 := hzero τ hτ hcardτ
  rw [hσ0, hτ0]

/-- A conditional-expectation identity gives a zero integral against an `m`-measurable multiplier.
-/
private lemma integral_sub_mul_eq_zero_of_condExp
    {m' : MeasurableSpace Ω} (hm : m' ≤ m) {f g h : Ω → ℝ}
    (hcond : g =ᵐ[P] P[f | m']) (hh : StronglyMeasurable[m'] h)
    (hf : Integrable f P) (hfh : Integrable (fun ω ↦ f ω * h ω) P) :
    ∫ ω, (f ω - g ω) * h ω ∂P = 0 := by
  have hmul : (fun ω ↦ (P[f | m']) ω * h ω) =ᵐ[P] P[fun ω ↦ f ω * h ω | m'] :=
    (condExp_mul_of_stronglyMeasurable_right hh hfh hf).symm
  have hcondmul : (fun ω ↦ g ω * h ω) =ᵐ[P] fun ω ↦ (P[f | m']) ω * h ω := by
    filter_upwards [hcond] with ω hω
    rw [hω]
  have hfg_int : Integrable (fun ω ↦ g ω * h ω) P :=
    ((integrable_condExp (μ := P) (f := fun ω ↦ f ω * h ω) (m := m')).congr hmul.symm).congr
      hcondmul.symm
  have h1 : ∫ ω, (f ω - g ω) * h ω ∂P =
      ∫ ω, f ω * h ω ∂P - ∫ ω, g ω * h ω ∂P := by
    have hfun : (fun ω ↦ (f ω - g ω) * h ω) = fun ω ↦ f ω * h ω - g ω * h ω := by
      funext ω; ring
    rw [hfun, integral_sub hfh hfg_int]
  have h2 : ∫ ω, g ω * h ω ∂P = ∫ ω, f ω * h ω ∂P := by
    rw [integral_congr_ae hcondmul, integral_congr_ae hmul]
    exact integral_condExp hm
  rw [h1, h2, sub_self]

omit [𝓕.IsRightContinuous] in
/-- For `s ≤ t` and `A ∈ 𝓕 s`, the set `A ∩ {s < σ ≤ t}` is measurable for the σ-field at
`t ∧ σ`. -/
private lemma measurableSet_inter_lt_le_ambientSpace_min
    {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ) {s t : ℝ≥0} (hst : s ≤ t)
    {A : Set Ω} (hA : MeasurableSet[𝓕 s] A) :
    MeasurableSet[((isStoppingTime_const 𝓕 t).min hσ).ambientSpace]
      (A ∩ {ω | (s : WithTop ℝ≥0) < σ ω ∧ σ ω ≤ (t : WithTop ℝ≥0)}) := by
  let rm : Ω → WithTop ℝ≥0 := fun ω ↦ min (t : WithTop ℝ≥0) (σ ω)
  have hrm : IsStoppingTime 𝓕 rm := (isStoppingTime_const 𝓕 t).min hσ
  change MeasurableSet[hrm.ambientSpace]
    (A ∩ {ω | (s : WithTop ℝ≥0) < σ ω ∧ σ ω ≤ (t : WithTop ℝ≥0)})
  let C : Set Ω := A ∩ {ω | (s : WithTop ℝ≥0) < σ ω ∧ σ ω ≤ (t : WithTop ℝ≥0)}
  have hAm : MeasurableSet A := 𝓕.le s A hA
  have hC_m : MeasurableSet C := by
    have hset : {ω | (s : WithTop ℝ≥0) < σ ω ∧ σ ω ≤ (t : WithTop ℝ≥0)} =
        {ω | σ ω ≤ (t : WithTop ℝ≥0)} \ {ω | σ ω ≤ (s : WithTop ℝ≥0)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h2, not_le.2 h1⟩
      · rintro ⟨h2, h1⟩; exact ⟨not_le.1 h1, h2⟩
    change MeasurableSet (A ∩ {ω | (s : WithTop ℝ≥0) < σ ω ∧ σ ω ≤ (t : WithTop ℝ≥0)})
    rw [show A ∩ {ω | (s : WithTop ℝ≥0) < σ ω ∧ σ ω ≤ (t : WithTop ℝ≥0)} =
        A ∩ ({ω | σ ω ≤ (t : WithTop ℝ≥0)} \ {ω | σ ω ≤ (s : WithTop ℝ≥0)}) from by rw [hset]]
    exact hAm.inter ((𝓕.le t _ (hσ t)).diff (𝓕.le s _ (hσ s)))
  have hCrm : ∀ ω ∈ C, rm ω = σ ω := by
    intro ω hω
    exact min_eq_right hω.2.2
  refine ⟨hC_m, fun v ↦ ?_⟩
  have hC_inter : C ∩ {ω | rm ω ≤ (v : WithTop ℝ≥0)} =
      C ∩ {ω | σ ω ≤ (v : WithTop ℝ≥0)} := by
    ext ω
    constructor
    · rintro ⟨hωC, hωv⟩
      exact ⟨hωC, by simpa only [Set.mem_ofPred_eq, hCrm ω hωC] using hωv⟩
    · rintro ⟨hωC, hωv⟩
      exact ⟨hωC, by simpa only [Set.mem_ofPred_eq, hCrm ω hωC] using hωv⟩
  rw [hC_inter]
  by_cases hvs : v < s
  · have hempty : C ∩ {ω | σ ω ≤ (v : WithTop ℝ≥0)} = ∅ := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hωC hωv
      have h1 : (s : WithTop ℝ≥0) < σ ω := hωC.2.1
      have h2 : σ ω ≤ (v : WithTop ℝ≥0) := hωv
      exact not_lt_of_ge (h2.trans (WithTop.coe_le_coe.2 hvs.le)) h1
    rw [hempty]
    exact @MeasurableSet.empty Ω (𝓕 v)
  · have hsv : s ≤ v := le_of_not_gt hvs
    by_cases hvt : v ≤ t
    · have hset : C ∩ {ω | σ ω ≤ (v : WithTop ℝ≥0)} =
          A ∩ ({ω | σ ω ≤ (v : WithTop ℝ≥0)} \ {ω | σ ω ≤ (s : WithTop ℝ≥0)}) := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_sdiff]
        constructor
        · rintro ⟨⟨hA, h1, _⟩, h3⟩
          exact ⟨hA, h3, not_le.2 h1⟩
        · rintro ⟨hA, h3, h1⟩
          exact ⟨⟨hA, not_le.1 h1, h3.trans (WithTop.coe_le_coe.2 hvt)⟩, h3⟩
      rw [hset]
      exact (𝓕.mono hsv A hA).inter ((hσ v).diff (𝓕.mono hsv _ (hσ s)))
    · have htv : t ≤ v := le_of_lt (lt_of_not_ge hvt)
      have hset : C ∩ {ω | σ ω ≤ (v : WithTop ℝ≥0)} = C := by
        ext ω
        constructor
        · intro h; exact h.1
        · intro h
          refine ⟨h, ?_⟩
          exact h.2.2.trans (WithTop.coe_le_coe.2 htv)
      rw [hset]
      refine (𝓕.mono (le_trans hst htv) A hA).inter ?_
      have hset2 : {ω | (s : WithTop ℝ≥0) < σ ω ∧ σ ω ≤ (t : WithTop ℝ≥0)} =
          {ω | σ ω ≤ (t : WithTop ℝ≥0)} \ {ω | σ ω ≤ (s : WithTop ℝ≥0)} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_sdiff]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h2, not_le.2 h1⟩
        · rintro ⟨h2, h1⟩; exact ⟨not_le.1 h1, h2⟩
      change MeasurableSet[𝓕 v] {ω | (s : WithTop ℝ≥0) < σ ω ∧ σ ω ≤ (t : WithTop ℝ≥0)}
      rw [hset2]
      exact (𝓕.mono htv _ (hσ t)).diff (𝓕.mono (le_trans hst htv) _ (hσ s))

set_option linter.style.haveILetI false in
/-- For a process of `𝓜²` and a bounded martingale with pointwise continuous paths, the product of
`I - I^σ` with `N^σ` is a martingale. -/
theorem martingale_sub_stoppedProcess_mul_stoppedProcess
    (h𝓕 : 𝓕.IsCompleteFor P) {I N : ℝ≥0 → Ω → ℝ}
    (hI : IsL2BoundedContinuousMartingale 𝓕 P I)
    (hN : IsL2BoundedContinuousMartingale 𝓕 P N)
    (hNcont_pt : ∀ ω, Continuous fun t ↦ N t ω)
    {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ) :
    Martingale (fun t ω ↦ (I t ω - stoppedProcess I σ t ω) * stoppedProcess N σ t ω) 𝓕 P := by
  let Iσ : ℝ≥0 → Ω → ℝ := stoppedProcess I σ
  let Nσ : ℝ≥0 → Ω → ℝ := stoppedProcess N σ
  let D : ℝ≥0 → Ω → ℝ := fun t ω ↦ (I t ω - Iσ t ω) * Nσ t ω
  have hIσ : IsL2BoundedContinuousMartingale 𝓕 P Iσ :=
    isL2BoundedContinuousMartingale_stoppedProcess h𝓕 hI hσ
  have hNσ : IsL2BoundedContinuousMartingale 𝓕 P Nσ :=
    isL2BoundedContinuousMartingale_stoppedProcess h𝓕 hN hσ
  have hIrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ I t ω :=
    hI.continuous.mono fun ω h => h.isRightContinuous
  have hN_meas : Measurable[hσ.ambientSpace] (stoppedValue N σ) :=
    measurable_stoppedValue_ambientSpace_of_isRightContinuous hN.martingale.stronglyAdapted
      (fun ω => (hNcont_pt ω).isRightContinuous) hσ
  have hDad : StronglyAdapted 𝓕 D :=
    (hI.martingale.stronglyAdapted.sub hIσ.martingale.stronglyAdapted).mul
      hNσ.martingale.stronglyAdapted
  have hDint (t : ℝ≥0) : Integrable (D t) P := by
    have h1 : MemLp (fun ω => I t ω - Iσ t ω) 2 P :=
      (isL2BoundedContinuousMartingale_memLp hI t).sub
        (isL2BoundedContinuousMartingale_memLp hIσ t)
    have h2 : MemLp (Nσ t) 2 P := isL2BoundedContinuousMartingale_memLp hNσ t
    exact h1.integrable_mul h2
  have hIset : ∀ t : ℝ≥0, Integrable (I t) P := fun t =>
    (isL2BoundedContinuousMartingale_memLp hI t).integrable (by norm_num)
  have hD_zero (u : ℝ≥0) : ∫ ω, D u ω ∂P = 0 := by
    let C0 : Set Ω := {ω | σ ω ≤ (u : WithTop ℝ≥0)}
    have hC0_amb : MeasurableSet[hσ.ambientSpace] C0 := measurableSet_le_ambientSpace hσ u
    have hC0m : MeasurableSet C0 := 𝓕.le u C0 (hσ u)
    let g : Ω → ℝ := C0.indicator (stoppedValue N σ)
    have hg_meas : StronglyMeasurable[hσ.ambientSpace] g :=
      hN_meas.stronglyMeasurable.indicator hC0_amb
    have hg_mem : MemLp g 2 P := by
      have hEq : g = C0.indicator (Nσ u) := by
        funext ω
        by_cases h : σ ω ≤ (u : WithTop ℝ≥0)
        · have hmem : ω ∈ C0 := h
          have hsp : Nσ u ω = stoppedValue N σ ω := by
            simp only [Nσ]
            exact stoppedProcess_eq_stoppedValue_of_le (X := N) h
          simp only [g, Set.indicator_of_mem hmem, hsp]
        · have hmem : ω ∉ C0 := h
          simp only [g, Set.indicator_of_notMem hmem]
      rw [hEq]
      exact (isL2BoundedContinuousMartingale_memLp hNσ u).indicator hC0m.nullMeasurableSet
    have hIg_int : Integrable (fun ω => I u ω * g ω) P :=
      (isL2BoundedContinuousMartingale_memLp hI u).integrable_mul hg_mem
    have hcond : Iσ u =ᵐ[P] P[I u | hσ.ambientSpace] :=
      (integrable_and_stoppedProcess_ae_eq_condExp hI.martingale hIrc hσ u).2
    have hm : hσ.ambientSpace ≤ m := fun A hA => hA.1
    have hzero := integral_sub_mul_eq_zero_of_condExp (P := P) (m := m) hm hcond hg_meas
      (hIset u) hIg_int
    have hDg : D u =ᵐ[P] fun ω => (I u ω - Iσ u ω) * g ω := by
      filter_upwards [] with ω
      by_cases h : σ ω ≤ (u : WithTop ℝ≥0)
      · have hmem : ω ∈ C0 := h
        have hsp : Nσ u ω = stoppedValue N σ ω := by
          simp only [Nσ]
          exact stoppedProcess_eq_stoppedValue_of_le (X := N) h
        simp only [g, Set.indicator_of_mem hmem, ← hsp, D]
      · have hmem : ω ∉ C0 := h
        have hspI : Iσ u ω = I u ω := by
          simp only [Iσ]
          exact stoppedProcess_eq_of_le (u := I) (τ := σ) (i := u) (le_of_lt (lt_of_not_ge h))
        simp only [g, Set.indicator_of_notMem hmem, D, hspI, sub_self, zero_mul]
    rw [integral_congr_ae hDg, hzero]
  have hD_fin (s t : ℝ≥0) (hst : s ≤ t) (A : Set Ω) (hA : MeasurableSet[𝓕 s] A) :
      ∫ ω in A, D t ω ∂P = ∫ ω in A, D s ω ∂P := by
    let E : Ω → ℝ := fun ω => D t ω - D s ω
    have hEint : Integrable E P := (hDint t).sub (hDint s)
    have hAm : MeasurableSet A := 𝓕.le s A hA
    have hst' : (s : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) := WithTop.coe_le_coe.2 hst
    let C1 : Set Ω := A ∩ {ω | σ ω ≤ (s : WithTop ℝ≥0)}
    let C2 : Set Ω := A ∩ {ω | (s : WithTop ℝ≥0) < σ ω ∧ σ ω ≤ (t : WithTop ℝ≥0)}
    let C3 : Set Ω := A ∩ {ω | (t : WithTop ℝ≥0) < σ ω}
    have hC1s : MeasurableSet[𝓕 s] C1 := hA.inter (hσ s)
    have hC1m : MeasurableSet C1 := 𝓕.le s C1 hC1s
    have hC2m : MeasurableSet C2 := by
      have hset : {ω | (s : WithTop ℝ≥0) < σ ω ∧ σ ω ≤ (t : WithTop ℝ≥0)} =
          {ω | σ ω ≤ (t : WithTop ℝ≥0)} \ {ω | σ ω ≤ (s : WithTop ℝ≥0)} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_sdiff]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h2, not_le.2 h1⟩
        · rintro ⟨h2, h1⟩; exact ⟨not_le.1 h1, h2⟩
      change MeasurableSet (A ∩ {ω | (s : WithTop ℝ≥0) < σ ω ∧ σ ω ≤ (t : WithTop ℝ≥0)})
      rw [show A ∩ {ω | (s : WithTop ℝ≥0) < σ ω ∧ σ ω ≤ (t : WithTop ℝ≥0)} =
          A ∩ ({ω | σ ω ≤ (t : WithTop ℝ≥0)} \ {ω | σ ω ≤ (s : WithTop ℝ≥0)}) from by rw [hset]]
      exact hAm.inter ((𝓕.le t _ (hσ t)).diff (𝓕.le s _ (hσ s)))
    have hC3m : MeasurableSet C3 := by
      have hset : {ω | (t : WithTop ℝ≥0) < σ ω} = {ω | σ ω ≤ (t : WithTop ℝ≥0)}ᶜ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
      change MeasurableSet (A ∩ {ω | (t : WithTop ℝ≥0) < σ ω})
      rw [show A ∩ {ω | (t : WithTop ℝ≥0) < σ ω} =
          A ∩ {ω | σ ω ≤ (t : WithTop ℝ≥0)}ᶜ from by rw [hset]]
      exact hAm.inter (𝓕.le t _ (hσ t)).compl
    -- Pointwise formula for D on `{σ ≤ u}` and `{u < σ}`.
    have hD_le (u : ℝ≥0) {ω : Ω} (h : σ ω ≤ (u : WithTop ℝ≥0)) :
        D u ω = (I u ω - I (σ ω).untopA ω) * N (σ ω).untopA ω := by
      have hIeq : Iσ u ω = I (σ ω).untopA ω := by
        simp only [Iσ]; exact stoppedProcess_eq_stoppedValue_of_le (X := I) h
      have hNeq : Nσ u ω = N (σ ω).untopA ω := by
        simp only [Nσ]; exact stoppedProcess_eq_stoppedValue_of_le (X := N) h
      simp only [D, hIeq, hNeq]
    have hD_gt (u : ℝ≥0) {ω : Ω} (h : ¬ σ ω ≤ (u : WithTop ℝ≥0)) : D u ω = 0 := by
      have hIeq : Iσ u ω = I u ω := by
        simp only [Iσ]
        exact stoppedProcess_eq_of_le (u := I) (τ := σ) (i := u) (le_of_lt (lt_of_not_ge h))
      simp only [D, hIeq, sub_self, zero_mul]
    -- Piece on C1.
    let h1 : Ω → ℝ := C1.indicator (Nσ s)
    have hh1 : StronglyMeasurable[𝓕 s] h1 :=
      (hNσ.martingale.stronglyAdapted s).indicator hC1s
    have hh1_mem : MemLp h1 2 P :=
      (isL2BoundedContinuousMartingale_memLp hNσ s).indicator hC1m.nullMeasurableSet
    have hh1_int : Integrable (fun ω => I t ω * h1 ω) P :=
      (isL2BoundedContinuousMartingale_memLp hI t).integrable_mul hh1_mem
    have hcond1 : I s =ᵐ[P] P[I t | 𝓕 s] := (hI.martingale.condExp_ae_eq hst).symm
    have hzero1 : ∫ ω, (I t ω - I s ω) * h1 ω ∂P = 0 :=
      integral_sub_mul_eq_zero_of_condExp (P := P) (m := m) (𝓕.le s) hcond1 hh1 (hIset t) hh1_int
    have hC1_int : ∫ ω, C1.indicator E ω ∂P = 0 := by
      have heq : (fun ω => C1.indicator E ω) =ᵐ[P] fun ω => (I t ω - I s ω) * h1 ω := by
        filter_upwards [] with ω
        by_cases hω : ω ∈ C1
        · have hω' : ω ∈ A ∧ σ ω ≤ (s : WithTop ℝ≥0) := by
            simpa only [C1, Set.mem_inter_iff, Set.mem_ofPred_eq] using hω
          have hσt : σ ω ≤ (t : WithTop ℝ≥0) := hω'.2.trans hst'
          have hDteq := hD_le t hσt
          have hDseq := hD_le s hω'.2
          have hNs : Nσ s ω = N (σ ω).untopA ω :=
            stoppedProcess_eq_stoppedValue_of_le (X := N) hω'.2
          simp only [h1, Set.indicator_of_mem hω]
          simp only [E, hDteq, hDseq, hNs]
          ring
        · simp only [h1, Set.indicator_of_notMem hω, mul_zero]
      rw [integral_congr_ae heq, hzero1]
    -- Piece on C2.
    let rm : Ω → WithTop ℝ≥0 := fun ω ↦ min (t : WithTop ℝ≥0) (σ ω)
    have hrm : IsStoppingTime 𝓕 rm := (isStoppingTime_const 𝓕 t).min hσ
    have hC2amb : MeasurableSet[hrm.ambientSpace] C2 :=
      measurableSet_inter_lt_le_ambientSpace_min hσ hst hA
    have hNrm_meas : Measurable[hrm.ambientSpace] (stoppedValue N rm) :=
      measurable_stoppedValue_ambientSpace_of_isRightContinuous hN.martingale.stronglyAdapted
        (fun ω => (hNcont_pt ω).isRightContinuous) hrm
    let h2 : Ω → ℝ := C2.indicator (stoppedValue N rm)
    have hh2 : StronglyMeasurable[hrm.ambientSpace] h2 :=
      hNrm_meas.stronglyMeasurable.indicator hC2amb
    have hh2_mem : MemLp h2 2 P := by
      have hEq : h2 = C2.indicator (Nσ t) := by
        funext ω
        by_cases hω : ω ∈ C2
        · have hω' : ω ∈ A ∧ (s : WithTop ℝ≥0) < σ ω ∧ σ ω ≤ (t : WithTop ℝ≥0) := by
            simpa only [C2, Set.mem_inter_iff, Set.mem_ofPred_eq] using hω
          have hsp : Nσ t ω = stoppedValue N rm ω := by
            have hmin : (rm ω).untopA = (min (t : WithTop ℝ≥0) (σ ω)).untopA := rfl
            have hle : σ ω ≤ (t : WithTop ℝ≥0) := hω'.2.2
            have h1' : Nσ t ω = N (σ ω).untopA ω := stoppedProcess_eq_stoppedValue_of_le (X := N) hle
            have h2' : stoppedValue N rm ω = N (σ ω).untopA ω := by
              simp only [stoppedValue, rm]
              rw [min_eq_right hle]
            exact h1'.trans h2'.symm
          simp only [h2, Set.indicator_of_mem hω, hsp.symm]
        · simp only [h2, Set.indicator_of_notMem hω]
      rw [hEq]
      exact (isL2BoundedContinuousMartingale_memLp hNσ t).indicator hC2m.nullMeasurableSet
    have hIh2_int : Integrable (fun ω => I t ω * h2 ω) P :=
      (isL2BoundedContinuousMartingale_memLp hI t).integrable_mul hh2_mem
    have hcond2a := integrable_and_stoppedProcess_ae_eq_condExp hI.martingale hIrc hrm t
    have hcond2 : Iσ t =ᵐ[P] P[I t | hrm.ambientSpace] := by
      filter_upwards [hcond2a.2] with ω hω
      have hsp : Iσ t ω = stoppedProcess I rm t ω := by
        simp only [Iσ, stoppedProcess, rm]
        congr 1
        rw [← min_assoc, min_self]
      rw [hsp]
      exact hω
    have hmrm : hrm.ambientSpace ≤ m := fun B hB => hB.1
    have hzero2 : ∫ ω, (I t ω - Iσ t ω) * h2 ω ∂P = 0 :=
      integral_sub_mul_eq_zero_of_condExp (P := P) (m := m) hmrm hcond2 hh2 (hIset t) hIh2_int
    have hC2_int : ∫ ω, C2.indicator E ω ∂P = 0 := by
      have heq : (fun ω => C2.indicator E ω) =ᵐ[P] fun ω => (I t ω - Iσ t ω) * h2 ω := by
        filter_upwards [] with ω
        by_cases hω : ω ∈ C2
        · have hω' : ω ∈ A ∧ (s : WithTop ℝ≥0) < σ ω ∧ σ ω ≤ (t : WithTop ℝ≥0) := by
            simpa only [C2, Set.mem_inter_iff, Set.mem_ofPred_eq] using hω
          have hDs0 : D s ω = 0 := by
            apply hD_gt s
            exact not_le.2 hω'.2.1
          have hDteq := hD_le t hω'.2.2
          have hIt : Iσ t ω = I (σ ω).untopA ω :=
            stoppedProcess_eq_stoppedValue_of_le (X := I) hω'.2.2
          have hNt : stoppedValue N rm ω = N (σ ω).untopA ω := by
            simp only [stoppedValue, rm]
            rw [min_eq_right hω'.2.2]
          simp only [h2, Set.indicator_of_mem hω]
          simp only [E, hDteq, hDs0, sub_zero, hIt, hNt]
        · simp only [h2, Set.indicator_of_notMem hω, mul_zero]
      rw [integral_congr_ae heq, hzero2]
    -- Piece on C3.
    have hC3_int : ∫ ω, C3.indicator E ω ∂P = 0 := by
      have hzero : ∀ ω, C3.indicator E ω = 0 := by
        intro ω
        by_cases hω : ω ∈ C3
        · have hω' : ω ∈ A ∧ (t : WithTop ℝ≥0) < σ ω := by
            simpa only [C3, Set.mem_inter_iff, Set.mem_ofPred_eq] using hω
          have hDs : D s ω = 0 := hD_gt s (not_le.2 (lt_of_le_of_lt hst' hω'.2))
          have hDt : D t ω = 0 := hD_gt t (not_le.2 hω'.2)
          rw [Set.indicator_of_mem hω]
          simp only [E, hDt, hDs, sub_self]
        · rw [Set.indicator_of_notMem hω]
      simp [hzero]
    have hpart : (fun ω => A.indicator E ω) =
        (fun ω => C1.indicator E ω) + (fun ω => C2.indicator E ω) + (fun ω => C3.indicator E ω) := by
      funext ω
      simp only [Pi.add_apply]
      by_cases hAω : ω ∈ A
      · by_cases h1 : σ ω ≤ (s : WithTop ℝ≥0)
        · have hmem1 : ω ∈ C1 := by simpa only [C1, Set.mem_inter_iff, Set.mem_ofPred_eq] using ⟨hAω, h1⟩
          have hnot2 : ω ∉ C2 := by
            intro hmem
            have h' : ω ∈ A ∧ (s : WithTop ℝ≥0) < σ ω ∧ σ ω ≤ (t : WithTop ℝ≥0) := by
              simpa only [C2, Set.mem_inter_iff, Set.mem_ofPred_eq] using hmem
            exact not_lt_of_ge h1 h'.2.1
          have hnot3 : ω ∉ C3 := by
            intro hmem
            have h' : ω ∈ A ∧ (t : WithTop ℝ≥0) < σ ω := by
              simpa only [C3, Set.mem_inter_iff, Set.mem_ofPred_eq] using hmem
            exact not_lt_of_ge (h1.trans hst') h'.2
          rw [Set.indicator_of_mem hAω, Set.indicator_of_mem hmem1,
            Set.indicator_of_notMem hnot2, Set.indicator_of_notMem hnot3]
          simp
        · by_cases h2 : σ ω ≤ (t : WithTop ℝ≥0)
          · have hmem2 : ω ∈ C2 := by
              simp only [C2, Set.mem_inter_iff, Set.mem_ofPred_eq]
              exact ⟨hAω, lt_of_not_ge h1, h2⟩
            have hnot1 : ω ∉ C1 := by
              intro hmem
              have h' : ω ∈ A ∧ σ ω ≤ (s : WithTop ℝ≥0) := by
                simpa only [C1, Set.mem_inter_iff, Set.mem_ofPred_eq] using hmem
              exact h1 h'.2
            have hnot3 : ω ∉ C3 := by
              intro hmem
              have h' : ω ∈ A ∧ (t : WithTop ℝ≥0) < σ ω := by
                simpa only [C3, Set.mem_inter_iff, Set.mem_ofPred_eq] using hmem
              exact not_lt_of_ge h2 h'.2
            rw [Set.indicator_of_mem hAω, Set.indicator_of_notMem hnot1,
              Set.indicator_of_mem hmem2, Set.indicator_of_notMem hnot3]
            simp
          · have hgt : (t : WithTop ℝ≥0) < σ ω := lt_of_not_ge h2
            have hmem3 : ω ∈ C3 := by
              simp only [C3, Set.mem_inter_iff, Set.mem_ofPred_eq]
              exact ⟨hAω, hgt⟩
            have hnot1 : ω ∉ C1 := by
              intro hmem
              have h' : ω ∈ A ∧ σ ω ≤ (s : WithTop ℝ≥0) := by
                simpa only [C1, Set.mem_inter_iff, Set.mem_ofPred_eq] using hmem
              exact h1 h'.2
            have hnot2 : ω ∉ C2 := by
              intro hmem
              have h' : ω ∈ A ∧ (s : WithTop ℝ≥0) < σ ω ∧ σ ω ≤ (t : WithTop ℝ≥0) := by
                simpa only [C2, Set.mem_inter_iff, Set.mem_ofPred_eq] using hmem
              exact h2 h'.2.2
            rw [Set.indicator_of_mem hAω, Set.indicator_of_notMem hnot1,
              Set.indicator_of_notMem hnot2, Set.indicator_of_mem hmem3]
            simp
      · have hnot1 : ω ∉ C1 := by
          intro hmem
          have h' : ω ∈ A ∧ σ ω ≤ (s : WithTop ℝ≥0) := by
            simpa only [C1, Set.mem_inter_iff, Set.mem_ofPred_eq] using hmem
          exact hAω h'.1
        have hnot2 : ω ∉ C2 := by
          intro hmem
          have h' : ω ∈ A ∧ (s : WithTop ℝ≥0) < σ ω ∧ σ ω ≤ (t : WithTop ℝ≥0) := by
            simpa only [C2, Set.mem_inter_iff, Set.mem_ofPred_eq] using hmem
          exact hAω h'.1
        have hnot3 : ω ∉ C3 := by
          intro hmem
          have h' : ω ∈ A ∧ (t : WithTop ℝ≥0) < σ ω := by
            simpa only [C3, Set.mem_inter_iff, Set.mem_ofPred_eq] using hmem
          exact hAω h'.1
        rw [Set.indicator_of_notMem hAω, Set.indicator_of_notMem hnot1,
          Set.indicator_of_notMem hnot2, Set.indicator_of_notMem hnot3]
        simp
    have hAint : ∫ ω in A, E ω ∂P = ∫ ω, A.indicator E ω ∂P := (integral_indicator hAm).symm
    have hsplit : ∫ ω, A.indicator E ω ∂P =
        ∫ ω, C1.indicator E ω ∂P + (∫ ω, C2.indicator E ω ∂P + ∫ ω, C3.indicator E ω ∂P) := by
      rw [hpart]
      have hint1 : Integrable (fun ω => C1.indicator E ω) P := hEint.indicator hC1m
      have hint2 : Integrable (fun ω => C2.indicator E ω) P := hEint.indicator hC2m
      have hint3 : Integrable (fun ω => C3.indicator E ω) P := hEint.indicator hC3m
      change ∫ ω, (((fun ω ↦ C1.indicator E ω) + (fun ω ↦ C2.indicator E ω)) ω +
          (fun ω ↦ C3.indicator E ω) ω) ∂P = _
      rw [integral_add (hint1.add hint2) hint3]
      change (∫ ω, ((fun ω ↦ C1.indicator E ω) ω + (fun ω ↦ C2.indicator E ω) ω) ∂P) +
          ∫ ω, (fun ω ↦ C3.indicator E ω) ω ∂P = _
      rw [integral_add hint1 hint2, add_assoc]
    have hEzero : ∫ ω in A, E ω ∂P = 0 := by
      rw [hAint, hsplit, hC1_int, hC2_int, hC3_int]; simp
    have hEsub : ∫ ω in A, E ω ∂P = ∫ ω in A, D t ω ∂P - ∫ ω in A, D s ω ∂P := by
      change ∫ ω in A, (D t ω - D s ω) ∂P = _
      exact integral_sub (hDint t).integrableOn (hDint s).integrableOn
    rw [hEsub] at hEzero
    exact sub_eq_zero.1 hEzero
  have htfae := martingale_tfae_integral_eq (𝓕 := 𝓕) (P := P) hDad hDint
  apply (htfae.out 3 1).mp
  intro ρ₀ τ₀ hρ₀ hτ₀ hcardρ hcardτ
  have hΩ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  have hzero (ρ₀ : Ω → ℝ≥0) (hρ₀ : IsStoppingTime 𝓕 (fun ω ↦ (ρ₀ ω : WithTop ℝ≥0)))
      (hcard : (Set.range ρ₀).encard ≤ 2) :
      ∫ ω, D (ρ₀ ω) ω ∂P = 0 := by
    obtain ⟨s, t, hst, B, hB, hval⟩ := exists_two_valued_of_encard_le_two hΩ hρ₀ hcard
    have hsplit : ∫ ω, D (ρ₀ ω) ω ∂P =
        ∫ ω in B, D s ω ∂P + ∫ ω in Bᶜ, D t ω ∂P :=
      integral_comp_two_valued (σ := ρ₀) (s := s) (t := t) (B := B) (f := D) hB hval
        (hDint s) (hDint t)
    have hB_eq : ∫ ω in B, D s ω ∂P = ∫ ω in B, D t ω ∂P := (hD_fin s t hst B hB).symm
    have hsum : ∫ ω in B, D t ω ∂P + ∫ ω in Bᶜ, D t ω ∂P = ∫ ω, D t ω ∂P :=
      integral_add_compl (𝓕.le s B hB) (hDint t)
    rw [hsplit, hB_eq, hsum, hD_zero t]
  have hρ0 := hzero ρ₀ hρ₀ hcardρ
  have hτ0 := hzero τ₀ hτ₀ hcardτ
  rw [hρ0, hτ0]

end Reduced

end Uniqueness

end Kallenberg.Internal.StochasticCalculus
