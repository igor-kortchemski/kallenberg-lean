/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticCalculus.DefinitionsCovariation
public import Kallenberg.Internal.StochasticCalculus.Stopped
public import Kallenberg.Internal.StochasticCalculus.Zero
public import Kallenberg.StochasticCalculus.DefinitionsIntegral
public import Kallenberg.Internal.StochasticCalculus.CovariationCauchySchwarz
public import Kallenberg.Internal.StochasticCalculus.CovariationStopping
public import Kallenberg.Internal.StochasticCalculus.CovariationIntegrability
public import Kallenberg.Internal.StochasticCalculus.MartingaleTerminalValues
public import Kallenberg.Internal.StochasticCalculus.SquareIntegrableCompleteness
public import Kallenberg.Internal.StochasticCalculus.CovariationVersionChecks
public import Kallenberg.Internal.StochasticCalculus.StieltjesPathCalculus
public import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
public import Kallenberg.Internal.StochasticCalculus.BoundedLocalMartingales
public import Kallenberg.Internal.StochasticCalculus.QuadraticVariationLinearity
public import Kallenberg.Internal.StochasticCalculus.FiniteVariationMartingales
public import Kallenberg.Martingale.OptionalTimes
public import Kallenberg.Martingale.OptionalSampling
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Process.Stopping
public import Kallenberg.Internal.StochasticCalculus.IntegralFoundations
public import Kallenberg.Internal.StochasticCalculus.IntegralReduction
public import Kallenberg.Internal.StochasticCalculus.IntegralRieszRepresentation

/-! # Auxiliary results ([kallenberg2021], 18.11: existence of the stochastic integral)

Lemmas for the proofs of the statements of `Kallenberg.StochasticCalculus.MartingaleIntegral`. -/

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
/-- In the reduced case, the covariation identity extends from `N ∈ 𝓜²` to all continuous local
martingales. -/
private theorem isCovariation_of_reduced_general
    (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ} (n : ℕ) {V : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hV : IsMartingaleIntegrand 𝓕 P M V)
    (hMstop : ∀ᵐ ω ∂P, ∀ t, M t ω = M (min t (n : ℝ≥0)) ω)
    (hK : ∫⁻ ω, increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2)
      (covariation 𝓕 P M M) (n : ℝ≥0) ω ∂P < ∞)
    {I : ℝ≥0 → Ω → ℝ} (hI : IsL2BoundedContinuousMartingale 𝓕 P I)
    {η : Ω → ℝ}
    (hIη : ∀ᵐ ω ∂P, Tendsto (fun t ↦ I t ω) atTop (𝓝 (η ω)))
    (hRiesz : ∀ N C : ℝ≥0 → Ω → ℝ, IsL2BoundedContinuousMartingale 𝓕 P N →
      IsCovariation 𝓕 P M N C → ∀ ξ : Ω → ℝ,
        (∀ᵐ ω ∂P, Tendsto (fun t ↦ N t ω) atTop (𝓝 (ξ ω))) →
          ∫ ω, η ω * ξ ω ∂P = ∫ ω, finiteVariationIntegral V C (n : ℝ≥0) ω ∂P) :
    ∀ N C : ℝ≥0 → Ω → ℝ, IsContinuousLocalMartingale 𝓕 P N →
      IsCovariation 𝓕 P M N C →
        IsCovariation 𝓕 P I N (finiteVariationIntegral V C) := by
  intro N C hN hC
  have hIcont : IsContinuousLocalMartingale 𝓕 P I :=
    isL2BoundedContinuousMartingale_isContinuousLocalMartingale hI
  obtain ⟨Nc, hNc_ad, hNc_cont, hNNc⟩ :=
    exists_continuous_indistinguishable h𝓕 hN.stronglyAdapted hN.continuous
  have hNc : IsContinuousLocalMartingale 𝓕 P Nc :=
    IsContinuousLocalMartingale.congr h𝓕 hN hNNc
  have hC_Nc : IsCovariation 𝓕 P M Nc C :=
    IsCovariation.congr h𝓕 hC (Indistinguishable.refl P M) hNNc
      (Indistinguishable.refl P C)
  let N₀ : ℝ≥0 → Ω → ℝ := fun t ω ↦ Nc t ω - Nc 0 ω
  have hN₀ : IsContinuousLocalMartingale 𝓕 P N₀ :=
    IsContinuousLocalMartingale.sub_initial hNc
  have hN₀_cont : ∀ ω, Continuous fun t ↦ N₀ t ω :=
    fun ω ↦ (hNc_cont ω).sub continuous_const
  have hC₀ : IsCovariation 𝓕 P M N₀ C :=
    isCovariation_comm.1
      ((isCovariation_sub_initial_iff h𝓕 hNc hM).1.1 (isCovariation_comm.1 hC_Nc))
  let G : ℝ≥0 → Ω → ℝ := finiteVariationIntegral V C
  have hVint₀ : IsVariationIntegrand 𝓕 P C V :=
    isVariationIntegrand_covariation h𝓕 hM hN₀ hV hC₀
  have hCad₀ : Adapted 𝓕 C :=
    (stronglyAdapted_of_isCovariation hM.stronglyAdapted hN₀.stronglyAdapted hC₀).adapted
  obtain ⟨hGad, hGcont, hG0, hGvar⟩ :=
    finiteVariationIntegral_adapted_continuous_zero_and_hasLocallyFiniteVariation h𝓕 hCad₀ hC.continuous hC.hasLocallyFiniteVariation hVint₀
  have hN₀_zero : ∀ ω, N₀ 0 ω = 0 := by
    intro ω; simp [N₀]
  have hN₀_zero_ae : ∀ᵐ ω ∂P, N₀ 0 ω = 0 := ae_of_all _ hN₀_zero
  obtain ⟨τ, hτ, hτ_bd⟩ := exists_isLocalizingSequence_bounded h𝓕 hN₀
  have hStopped_mart : ∀ k : ℕ,
      Martingale (stoppedProcess (fun t ω ↦ I t ω * N₀ t ω - G t ω) (τ k)) 𝓕 P := by
    intro k
    let Nk : ℝ≥0 → Ω → ℝ := stoppedProcess N₀ (τ k)
    let Ck : ℝ≥0 → Ω → ℝ := stoppedProcess C (τ k)
    have hτk : IsStoppingTime 𝓕 (τ k) := hτ.isStoppingTime k
    have hNk_cont : ∀ ω, Continuous fun t ↦ Nk t ω :=
      fun ω ↦ continuous_stoppedProcess (hN₀_cont ω) (τ k)
    have hNk_zero : ∀ᵐ ω ∂P, Nk 0 ω = 0 := by
      filter_upwards [hN₀_zero_ae] with ω hω
      simp only [Nk, stoppedProcess_zero_time]
      exact hω
    obtain ⟨hMk, Ckbd, hCkbd⟩ := hτ_bd k
    have hNk_mart : Martingale Nk 𝓕 P := by
      have hfun : (fun t ω ↦ stoppedProcess N₀ (τ k) t ω - N₀ 0 ω) = Nk := by
        funext t ω
        simp [Nk, hN₀_zero]
      rw [hfun] at hMk
      exact hMk
    have hNk_bd : ∃ C' : ℝ, ∀ᵐ ω ∂P, ∀ t, |Nk t ω| ≤ C' := by
      refine ⟨Ckbd, ?_⟩
      filter_upwards [hCkbd] with ω hω t
      simpa [Nk, hN₀_zero] using hω t
    have hNk_L2 : IsL2BoundedContinuousMartingale 𝓕 P Nk :=
      isL2BoundedContinuousMartingale_of_bounded hNk_mart
        (ae_of_all _ hNk_cont) hNk_zero hNk_bd
    have hCk : IsCovariation 𝓕 P M Nk Ck :=
      isCovariation_stopped_process_of_isCovariation h𝓕 hM hN₀ hC₀ hτk
    have hMk_mart : Martingale (fun t ω ↦ I t ω * Nk t ω - finiteVariationIntegral V Ck t ω) 𝓕 P :=
      reduced_martingale_of_riesz h𝓕 n hM hV hMstop hK hI hIη hRiesz Nk Ck hNk_L2 hCk
    have hCk_int : ∀ᵐ ω ∂P, ∀ t,
        finiteVariationIntegral V Ck t ω = stoppedProcess G (τ k) t ω := by
      filter_upwards [hC.hasLocallyFiniteVariation, hC.continuous] with ω hvar hcont t
      exact finiteVariationIntegral_stoppedProcess (A := C) (V := V) hvar hcont.isRightContinuous
        (τ k) t
    have hMk_mart' : Martingale
        (fun t ω ↦ I t ω * Nk t ω - stoppedProcess G (τ k) t ω) 𝓕 P :=
      Martingale.congr_ae h𝓕 hMk_mart fun t => by
        filter_upwards [hCk_int] with ω hω
        rw [hω t]
    have hD := martingale_sub_stoppedProcess_mul_stoppedProcess h𝓕 hI hNk_L2 hNk_cont hτk
    have hD' : Martingale
        (fun t ω ↦ (I t ω - stoppedProcess I (τ k) t ω) * Nk t ω) 𝓕 P := by
      refine Martingale.congr_ae h𝓕 hD fun t => ?_
      filter_upwards [] with ω
      have hstopEq : stoppedProcess Nk (τ k) = Nk :=
        stoppedProcess_stoppedProcess_of_le_left (u := N₀) (τ := τ k) (σ := τ k) le_rfl
      have hstop : stoppedProcess Nk (τ k) t ω = Nk t ω := congrFun (congrFun hstopEq t) ω
      rw [hstop]
    have hX_mart : Martingale (stoppedProcess (fun t ω ↦ I t ω * N₀ t ω - G t ω) (τ k)) 𝓕 P := by
      have hsub := hMk_mart'.sub hD'
      refine Martingale.congr_ae h𝓕 hsub fun t => ?_
      filter_upwards [] with ω
      simp only [Pi.sub_apply, stoppedProcess, Nk]
      ring
    exact hX_mart
  let X : ℝ≥0 → Ω → ℝ := fun t ω ↦ I t ω * N₀ t ω - G t ω
  have hXad : StronglyAdapted 𝓕 X :=
    (hI.martingale.stronglyAdapted.mul hN₀.stronglyAdapted).sub hGad.stronglyAdapted
  have hX0 : ∀ᵐ ω ∂P, X 0 ω = 0 := by
    filter_upwards [hI.zero, hG0] with ω hI0 hG0ω
    change I 0 ω * N₀ 0 ω - finiteVariationIntegral V C 0 ω = 0
    rw [hI0, hN₀_zero, zero_mul, zero_sub, hG0ω, neg_zero]
  have hloc : IsLocalMartingale 𝓕 P X := by
    refine ⟨hXad, τ, hτ, fun k => ?_⟩
    refine Martingale.congr_ae h𝓕 (hStopped_mart k) fun t => ?_
    filter_upwards [hX0] with ω hω
    simp [X, hω]
  have hCovN₀ : IsCovariation 𝓕 P I N₀ G := ⟨hGcont, hG0, hGvar, hloc⟩
  have hIind : Indistinguishable P I (fun t ω ↦ I t ω - I 0 ω) := by
    filter_upwards [hI.zero] with ω hω t
    simp [hω]
  have hCovN₀' : IsCovariation 𝓕 P (fun t ω ↦ I t ω - I 0 ω) N₀ G :=
    IsCovariation.congr h𝓕 hCovN₀ hIind (Indistinguishable.refl P N₀)
      (Indistinguishable.refl P G)
  have hCovNc : IsCovariation 𝓕 P I Nc G :=
    (isCovariation_sub_initial_iff h𝓕 hIcont hNc).2.2 (by simpa [N₀] using hCovN₀')
  exact IsCovariation.congr h𝓕 hCovNc (Indistinguishable.refl P I) hNNc.symm
    (Indistinguishable.refl P G)

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- A version of a stochastic integral is a stochastic integral. -/
private lemma IsStochasticIntegral.congr (h𝓕 : 𝓕.IsCompleteFor P) {M V I I' : ℝ≥0 → Ω → ℝ}
    (hI : IsStochasticIntegral 𝓕 P M V I) (hII' : Indistinguishable P I I') :
    IsStochasticIntegral 𝓕 P M V I' := by
  refine ⟨hI.integrator, hI.integrand,
    IsContinuousLocalMartingale.congr h𝓕 hI.isContinuousLocalMartingale hII', ?_, ?_⟩
  · filter_upwards [hI.zero, hII'] with ω h0 hω
    rw [← hω 0, h0]
  · intro N C hN hC
    exact IsCovariation.congr h𝓕 (hI.isCovariation N C hN hC) hII'
      (Indistinguishable.refl P N) (Indistinguishable.refl P (finiteVariationIntegral V C))

/-- In the reduced case, there is a stochastic integral for `V` with respect to `M`. -/
private theorem exists_reduced_isStochasticIntegral
    (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ} (n : ℕ) {V : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hV : IsMartingaleIntegrand 𝓕 P M V)
    (hMstop : ∀ᵐ ω ∂P, ∀ t, M t ω = M (min t (n : ℝ≥0)) ω)
    (hK : ∫⁻ ω, increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2)
      (covariation 𝓕 P M M) (n : ℝ≥0) ω ∂P < ∞) :
    ∃ I : ℝ≥0 → Ω → ℝ, IsL2BoundedContinuousMartingale 𝓕 P I ∧
      IsStochasticIntegral 𝓕 P M V I := by
  obtain ⟨I, η, hI, hIη, hRiesz⟩ := reducedRiesz_exists h𝓕 n hM hV hK
  have hCov := isCovariation_of_reduced_general h𝓕 n hM hV hMstop hK hI hIη hRiesz
  refine ⟨I, hI, hM, hV, isL2BoundedContinuousMartingale_isContinuousLocalMartingale hI, hI.zero, ?_⟩
  intro N C hN hC
  exact hCov N C hN hC

set_option linter.style.haveILetI false in
/-- [kallenberg2021], Theorem 18.11 (Itô, Kunita, Watanabe), existence: for a continuous local
martingale `M` and `V` in `L(M)`, there is a continuous local martingale `V · M`, `0` at time `0`,
with `[V · M, N] = V · [M, N]` for every continuous local martingale `N`. It may be taken
continuous and `0` at time `0` for every `ω`. -/
theorem exists_isStochasticIntegral (h𝓕 : 𝓕.IsCompleteFor P) {M V : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hV : IsMartingaleIntegrand 𝓕 P M V) :
    ∃ I : ℝ≥0 → Ω → ℝ, IsStochasticIntegral 𝓕 P M V I ∧
      ∀ ω, (Continuous fun t ↦ I t ω) ∧ I 0 ω = 0 := by
  let Q : ℝ≥0 → Ω → ℝ := covariation 𝓕 P M M
  have hQ : IsCovariation 𝓕 P M M Q := (isCovariation_covariation h𝓕 hM hM).1
  let W : ℝ≥0 → Ω → ℝ≥0∞ := fun t ω ↦ increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q t ω
  have hQad : Adapted 𝓕 Q :=
    (stronglyAdapted_of_isCovariation hM.stronglyAdapted hM.stronglyAdapted hQ).adapted
  have hQmono : ∀ᵐ ω ∂P, Monotone fun t ↦ Q t ω := ae_monotone_covariation h𝓕 hM
  have hWprog : IsStronglyProgressive 𝓕 (fun s ω ↦ ‖V s ω‖ₑ ^ 2) :=
    isStronglyProgressive_enorm_sq hV.isStronglyProgressive
  have hW := adapted_increasingIntegral_and_continuous_of_lt_top h𝓕 hQad hQmono hQ.continuous hWprog
  have hWad : Adapted 𝓕 W := hW.1
  have hWcont : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω := by
    filter_upwards [hW.2, hV.lt_top] with ω hcont hfin
    exact hcont hfin
  let Wr : ℝ≥0 → Ω → ℝ := fun t ω ↦ (W t ω).toReal
  have hWr_ad : Adapted 𝓕 Wr := fun t ↦ (hWad t).ennreal_toReal
  have hWr_cont : ∀ᵐ ω ∂P, Continuous fun t ↦ Wr t ω := by
    filter_upwards [hWcont, hV.lt_top] with ω hcont hfin
    rw [continuous_iff_continuousAt]
    intro t
    exact ContinuousAt.comp (f := fun s ↦ W s ω) (g := ENNReal.toReal)
      (ENNReal.continuousAt_toReal (ne_of_lt (hfin t))) hcont.continuousAt
  obtain ⟨W', hW'ad, hW'cont, hWrW'⟩ :=
    exists_continuous_indistinguishable h𝓕 hWr_ad.stronglyAdapted hWr_cont
  have hW'0 : ∀ᵐ ω ∂P, W' 0 ω = 0 := by
    have hWr0 : ∀ ω, Wr 0 ω = 0 := by
      intro ω
      simp [Wr, W, increasingIntegral]
    filter_upwards [hWrW'] with ω hω
    rw [← hω 0, hWr0 ω]
  have hW_ofReal : ∀ᵐ ω ∂P, ∀ t, W t ω = ENNReal.ofReal (W' t ω) := by
    filter_upwards [hWrW', hV.lt_top] with ω hω hfin t
    rw [← hω t]
    exact (ENNReal.ofReal_toReal (ne_of_lt (hfin t))).symm
  let ρ : ℕ → Ω → WithTop ℝ≥0 := fun n ↦ debut {p : ℝ≥0 × Ω | (n : ℝ) ≤ W' p.1 p.2}
  have hρ : IsLocalizingSequence 𝓕 ρ P := isLocalizingSequence_firstLevel h𝓕 hW'ad hW'cont
  let τ : ℕ → Ω → WithTop ℝ≥0 := fun n ω ↦ min (ρ n ω) ((n : ℝ≥0) : WithTop ℝ≥0)
  have hτ : IsLocalizingSequence 𝓕 τ P := hρ.min (isLocalizingSequence_natCast 𝓕 P)
  have hτ_le_n : ∀ n ω, τ n ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0) := fun n ω ↦ min_le_right _ _
  have hMn_ex : ∀ n : ℕ, ∃ I : ℝ≥0 → Ω → ℝ,
      IsL2BoundedContinuousMartingale 𝓕 P I ∧
        IsStochasticIntegral 𝓕 P (stoppedProcess M (τ n)) V I := by
    intro n
    have hτn : IsStoppingTime 𝓕 (τ n) := hτ.isStoppingTime n
    have hMn : IsContinuousLocalMartingale 𝓕 P (stoppedProcess M (τ n)) :=
      isContinuousLocalMartingale_stoppedProcess h𝓕 hM hτn
    have hMnstop : ∀ᵐ ω ∂P, ∀ t, stoppedProcess M (τ n) t ω =
        stoppedProcess M (τ n) (min t (n : ℝ≥0)) ω := by
      refine ae_of_all _ fun ω t ↦ ?_
      simp only [stoppedProcess]
      have hmin : (min ((min t (n : ℝ≥0) : ℝ≥0) : WithTop ℝ≥0) (τ n ω)).untopA =
          (min (t : WithTop ℝ≥0) (τ n ω)).untopA := by
        rw [show ((min t (n : ℝ≥0) : ℝ≥0) : WithTop ℝ≥0) =
            min (t : WithTop ℝ≥0) ((n : ℝ≥0) : WithTop ℝ≥0) by rw [WithTop.coe_min]]
        rw [min_assoc, min_eq_right (hτ_le_n n ω)]
      rw [hmin]
    have hW_le_n : ∀ᵐ ω ∂P, W ((τ n ω).untopA) ω ≤ (n : ℝ≥0∞) := by
      filter_upwards [hW'0, hW_ofReal] with ω hW'0ω hOf
      have hτfin : τ n ω ≠ ⊤ := ne_top_of_le_ne_top (by simp) (hτ_le_n n ω)
      have ht0eq : (((τ n ω).untopA : ℝ≥0) : WithTop ℝ≥0) = τ n ω := by
        rw [WithTop.untopA_eq_untop hτfin]
        exact WithTop.coe_untop _ hτfin
      have hleρ : (((τ n ω).untopA : ℝ≥0) : WithTop ℝ≥0) ≤ ρ n ω := by
        rw [ht0eq]
        exact min_le_left _ _
      have hminρ : min (((τ n ω).untopA : ℝ≥0) : WithTop ℝ≥0) (ρ n ω) =
          (((τ n ω).untopA : ℝ≥0) : WithTop ℝ≥0) := min_eq_left hleρ
      have hsp : stoppedProcess W' (ρ n) ((τ n ω).untopA) ω = W' ((τ n ω).untopA) ω := by
        simp only [stoppedProcess]
        rw [hminρ, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
      have h0le : W' 0 ω ≤ (n : ℝ) := by
        rw [hW'0ω]; exact Nat.cast_nonneg n
      have hle : W' ((τ n ω).untopA) ω ≤ (n : ℝ) := by
        rw [← hsp]
        exact stoppedProcess_firstLevel_le (Y := W') (c := (n : ℝ)) (hW'cont ω) h0le _
      rw [hOf ((τ n ω).untopA), ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal hle
    have hcov_ind : Indistinguishable P
        (covariation 𝓕 P (stoppedProcess M (τ n)) (stoppedProcess M (τ n)))
        (stoppedProcess Q (τ n)) := by
      have h1 := (isCovariation_covariation h𝓕 hMn hMn).1
      have h2 := (isCovariation_stoppedProcess h𝓕 hM hM hQ hτn).2
      exact isCovariation_unique h𝓕 hMn hMn h1 h2
    have hpathCov := (pathMeasure_congr_of_indistinguishable hcov_ind).1
    have hpoint : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2)
          (covariation 𝓕 P (stoppedProcess M (τ n)) (stoppedProcess M (τ n))) t ω ≤ (n : ℝ≥0∞) := by
      filter_upwards [hpathCov, hQmono, hQ.continuous, hQ.zero, hW_le_n] with ω hpm hQm hQc hQ0 hWle
      intro t
      simp only [increasingIntegral]
      rw [hpm]
      change increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) (stoppedProcess Q (τ n)) t ω ≤ (n : ℝ≥0∞)
      have hτfin : τ n ω ≠ ⊤ := ne_top_of_le_ne_top (by simp) (hτ_le_n n ω)
      have ht0eq : (((τ n ω).untopA : ℝ≥0) : WithTop ℝ≥0) = τ n ω := by
        rw [WithTop.untopA_eq_untop hτfin]
        exact WithTop.coe_untop _ hτfin
      rw [increasingIntegral_stoppedProcess (W := fun s ω ↦ ‖V s ω‖ₑ ^ 2) (A := Q)
        (ω := ω) (τ := τ n) hQm hQc.isRightContinuous hQ0 ht0eq.symm t]
      exact (increasingIntegral_mono_time (min_le_right _ _)).trans hWle
    have hVMn : IsMartingaleIntegrand 𝓕 P (stoppedProcess M (τ n)) V := by
      have hiff := (isMartingaleIntegrand_iff_and_stepProcess h𝓕 hMn
        (isCovariation_covariation h𝓕 hMn hMn).1).1 V
      refine hiff.mpr ⟨hV.isStronglyProgressive, ?_⟩
      filter_upwards [hpoint] with ω hω t
      exact lt_of_le_of_lt (hω t) (by simp)
    have hK_n : ∫⁻ ω, increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2)
        (covariation 𝓕 P (stoppedProcess M (τ n)) (stoppedProcess M (τ n))) (n : ℝ≥0) ω ∂P < ∞ := by
      have hbound : ∫⁻ ω, increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2)
          (covariation 𝓕 P (stoppedProcess M (τ n)) (stoppedProcess M (τ n))) (n : ℝ≥0) ω ∂P ≤
          (n : ℝ≥0∞) := by
        calc _ ≤ ∫⁻ _, (n : ℝ≥0∞) ∂P :=
              lintegral_mono_ae (hpoint.mono fun ω hω ↦ hω (n : ℝ≥0))
          _ = n := by simp
      exact lt_of_le_of_lt hbound (by simp)
    exact exists_reduced_isStochasticIntegral h𝓕 n hMn hVMn hMnstop hK_n
  choose I hI_L2 hI_stoch using hMn_ex
  have hI_cont (n : ℕ) : IsContinuousLocalMartingale 𝓕 P (I n) :=
    (hI_stoch n).isContinuousLocalMartingale
  have hI_zero (n : ℕ) : ∀ᵐ ω ∂P, I n 0 ω = 0 := (hI_stoch n).zero
  have hMstep : ∀ n : ℕ, Indistinguishable P (stoppedProcess (stoppedProcess M (τ (n + 1))) (τ n))
      (stoppedProcess M (τ n)) := by
    intro n
    filter_upwards [hτ.mono] with ω hmono t
    rw [stoppedProcess_stoppedProcess']
    have hmin : min (τ n ω) (τ (n + 1) ω) = τ n ω :=
      min_eq_left (hmono (Nat.le_succ n))
    exact stoppedProcess_congr_time (M := M) hmin t
  have hI'_stoch : ∀ n : ℕ, IsStochasticIntegral 𝓕 P (stoppedProcess M (τ n)) V
      (stoppedProcess (I (n + 1)) (τ n)) := by
    intro n
    have hτn : IsStoppingTime 𝓕 (τ n) := hτ.isStoppingTime n
    have hMn1 : IsContinuousLocalMartingale 𝓕 P (stoppedProcess M (τ (n + 1))) :=
      isContinuousLocalMartingale_stoppedProcess h𝓕 hM (hτ.isStoppingTime (n + 1))
    have hMn : IsContinuousLocalMartingale 𝓕 P (stoppedProcess M (τ n)) :=
      isContinuousLocalMartingale_stoppedProcess h𝓕 hM hτn
    have hIn1_cont : IsContinuousLocalMartingale 𝓕 P (I (n + 1)) := hI_cont (n + 1)
    have hIn1_zero : ∀ᵐ ω ∂P, I (n + 1) 0 ω = 0 := hI_zero (n + 1)
    refine ⟨hMn, (hI_stoch n).integrand,
      isContinuousLocalMartingale_stoppedProcess h𝓕 hIn1_cont hτn, ?_, ?_⟩
    · filter_upwards [hIn1_zero] with ω hω
      rw [stoppedProcess_zero_time, hω]
    · intro N C hN hC
      let C1 : ℝ≥0 → Ω → ℝ := covariation 𝓕 P (stoppedProcess M (τ (n + 1))) N
      have hC1 : IsCovariation 𝓕 P (stoppedProcess M (τ (n + 1))) N C1 :=
        (isCovariation_covariation h𝓕 hMn1 hN).1
      have hC1stop0 : IsCovariation 𝓕 P (stoppedProcess (stoppedProcess M (τ (n + 1))) (τ n)) N
          (stoppedProcess C1 (τ n)) :=
        (isCovariation_stoppedProcess h𝓕 hMn1 hN hC1 hτn).1
      have hC1stop : IsCovariation 𝓕 P (stoppedProcess M (τ n)) N (stoppedProcess C1 (τ n)) :=
        IsCovariation.congr h𝓕 hC1stop0 (hMstep n) (Indistinguishable.refl P N)
          (Indistinguishable.refl P (stoppedProcess C1 (τ n)))
      have hCind : Indistinguishable P (stoppedProcess C1 (τ n)) C :=
        isCovariation_unique h𝓕 hMn hN hC1stop hC
      have hIn1_cov : IsCovariation 𝓕 P (I (n + 1)) N
          (finiteVariationIntegral V C1) :=
        (hI_stoch (n + 1)).isCovariation N C1 hN hC1
      have hStop := isCovariation_stoppedProcess h𝓕 hIn1_cont hN hIn1_cov hτn
      have hFVstep : ∀ᵐ ω ∂P, ∀ t, stoppedProcess (finiteVariationIntegral V C1) (τ n) t ω =
          finiteVariationIntegral V (stoppedProcess C1 (τ n)) t ω := by
        filter_upwards [hC1.hasLocallyFiniteVariation, hC1.continuous] with ω hvar hcont t
        exact (finiteVariationIntegral_stoppedProcess (A := C1) (V := V) hvar
          hcont.isRightContinuous (τ n) t).symm
      have hFVind : Indistinguishable P (stoppedProcess (finiteVariationIntegral V C1) (τ n))
          (finiteVariationIntegral V C) := by
        have h2 := finiteVariationIntegral_congr_of_indistinguishable (V := V) hCind
        filter_upwards [hFVstep, h2] with ω h1 h2ω t
        rw [h1 t, h2ω t]
      exact IsCovariation.congr h𝓕 hStop.1
        (Indistinguishable.refl P (stoppedProcess (I (n + 1)) (τ n)))
        (Indistinguishable.refl P N) hFVind
  have hagree : ∀ n : ℕ, Indistinguishable P (I n) (stoppedProcess (I (n + 1)) (τ n)) := by
    intro n
    have hτn : IsStoppingTime 𝓕 (τ n) := hτ.isStoppingTime n
    have hI'cont : IsContinuousLocalMartingale 𝓕 P (stoppedProcess (I (n + 1)) (τ n)) :=
      isContinuousLocalMartingale_stoppedProcess h𝓕 (hI_cont (n + 1)) hτn
    have hI'zero : ∀ᵐ ω ∂P, stoppedProcess (I (n + 1)) (τ n) 0 ω = 0 := by
      filter_upwards [hI_zero (n + 1)] with ω hω
      rw [stoppedProcess_zero_time, hω]
    refine eq_of_forall_isCovariation h𝓕 (hI_cont n) hI'cont (hI_zero n) hI'zero ?_
    intro N C hN hC
    let C0 : ℝ≥0 → Ω → ℝ := covariation 𝓕 P (stoppedProcess M (τ n)) N
    have hC0 : IsCovariation 𝓕 P (stoppedProcess M (τ n)) N C0 :=
      (isCovariation_covariation h𝓕 (isContinuousLocalMartingale_stoppedProcess h𝓕 hM hτn) hN).1
    have hA : IsCovariation 𝓕 P (I n) N (finiteVariationIntegral V C0) :=
      (hI_stoch n).isCovariation N C0 hN hC0
    have hB : IsCovariation 𝓕 P (stoppedProcess (I (n + 1)) (τ n)) N
        (finiteVariationIntegral V C0) :=
      (hI'_stoch n).isCovariation N C0 hN hC0
    have hVind : Indistinguishable P (finiteVariationIntegral V C0) C :=
      isCovariation_unique h𝓕 (hI_cont n) hN hA hC
    exact IsCovariation.congr h𝓕 hB (Indistinguishable.refl P _)
      (Indistinguishable.refl P N) hVind
  have hZ : ∀ n : ℕ, Indistinguishable P (stoppedProcess (I n) (τ n))
      (stoppedProcess (I (n + 1)) (τ n)) := by
    intro n
    have h1 := indistinguishable_stoppedProcess (hagree n) (τ n)
    have hdouble : stoppedProcess (stoppedProcess (I (n + 1)) (τ n)) (τ n) =
        stoppedProcess (I (n + 1)) (τ n) :=
      stoppedProcess_stoppedProcess_of_le_left (u := I (n + 1)) (τ := τ n) (σ := τ n) le_rfl
    rwa [hdouble] at h1
  obtain ⟨Ig, hIg_stop, hIg_val, hIg_ad0, hIg_cont0, -⟩ := exists_glue h𝓕 hτ (Z := I) hZ
  have hIg_cont : ∀ᵐ ω ∂P, Continuous fun t ↦ Ig t ω :=
    hIg_cont0 fun n ↦ (hI_cont n).continuous
  have hIg_ad : StronglyAdapted 𝓕 Ig :=
    hIg_ad0 fun n ↦ (hI_cont n).stronglyAdapted
  have hIg_zero : ∀ᵐ ω ∂P, Ig 0 ω = 0 := by
    filter_upwards [hIg_val, hI_zero 0] with ω hval hzero
    rw [hval 0 0 (by simp), hzero]
  have hIg_rc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ Ig t ω :=
    hIg_cont.mono fun ω h => h.isRightContinuous
  have hIg_local_mart : IsLocalMartingale 𝓕 P Ig := by
    refine (isLocalMartingale_iff_forall_stoppedProcess h𝓕 hIg_rc hτ).2 fun n ↦ ?_
    have hIn_stop : IsLocalMartingale 𝓕 P (stoppedProcess (I n) (τ n)) :=
      isLocalMartingale_stoppedProcess h𝓕 (hI_cont n).toIsLocalMartingale
        ((hI_cont n).continuous.mono fun ω h ↦ h.isRightContinuous) (hτ.isStoppingTime n)
    exact IsLocalMartingale.congr_indistinguishable h𝓕 hIn_stop (hIg_stop n).symm
  have hIg_stoch : IsStochasticIntegral 𝓕 P M V Ig := by
    refine ⟨hM, hV, ⟨hIg_local_mart, hIg_cont⟩, hIg_zero, ?_⟩
    intro N C hN hC
    let G : ℝ≥0 → Ω → ℝ := finiteVariationIntegral V C
    have hVint : IsVariationIntegrand 𝓕 P C V :=
      isVariationIntegrand_covariation h𝓕 hM hN hV hC
    have hCad : Adapted 𝓕 C :=
      (stronglyAdapted_of_isCovariation hM.stronglyAdapted hN.stronglyAdapted hC).adapted
    obtain ⟨hGad, hGcont, hG0, hGvar⟩ :=
      finiteVariationIntegral_adapted_continuous_zero_and_hasLocallyFiniteVariation h𝓕 hCad hC.continuous hC.hasLocallyFiniteVariation hVint
    have hXrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ Ig t ω * N t ω - G t ω := by
      filter_upwards [hIg_cont, hN.continuous, hGcont] with ω h1 h2 h3
      exact ((h1.mul h2).sub h3).isRightContinuous
    have hXloc : IsLocalMartingale 𝓕 P (fun t ω ↦ Ig t ω * N t ω - G t ω) := by
      refine (isLocalMartingale_iff_forall_stoppedProcess h𝓕 hXrc hτ).2 fun n ↦ ?_
      have hτn : IsStoppingTime 𝓕 (τ n) := hτ.isStoppingTime n
      have hCn : IsCovariation 𝓕 P (stoppedProcess M (τ n)) N (stoppedProcess C (τ n)) :=
        (isCovariation_stoppedProcess h𝓕 hM hN hC hτn).1
      have hIn_cov : IsCovariation 𝓕 P (I n) N
          (finiteVariationIntegral V (stoppedProcess C (τ n))) :=
        (hI_stoch n).isCovariation N (stoppedProcess C (τ n)) hN hCn
      have hFVstep : ∀ᵐ ω ∂P, ∀ t, finiteVariationIntegral V (stoppedProcess C (τ n)) t ω =
          stoppedProcess G (τ n) t ω := by
        filter_upwards [hC.hasLocallyFiniteVariation, hC.continuous] with ω hvar hcont t
        exact finiteVariationIntegral_stoppedProcess (A := C) (V := V) hvar hcont.isRightContinuous
          (τ n) t
      have hFVind : Indistinguishable P (finiteVariationIntegral V (stoppedProcess C (τ n)))
          (stoppedProcess G (τ n)) := by
        filter_upwards [hFVstep] with ω hω t
        exact hω t
      have hIn_cov' : IsCovariation 𝓕 P (I n) N (stoppedProcess G (τ n)) :=
        IsCovariation.congr h𝓕 hIn_cov (Indistinguishable.refl P (I n))
          (Indistinguishable.refl P N) hFVind
      have hStop := isCovariation_stoppedProcess h𝓕 (hI_cont n) hN hIn_cov' hτn
      have hGdouble : Indistinguishable P (stoppedProcess (stoppedProcess G (τ n)) (τ n))
          (stoppedProcess G (τ n)) := by
        filter_upwards [] with ω t
        have hfun := congrFun (congrFun
          (stoppedProcess_stoppedProcess_of_le_left (u := G) (τ := τ n) (σ := τ n) le_rfl) t) ω
        exact hfun
      have hCovIgStopped : IsCovariation 𝓕 P (stoppedProcess Ig (τ n))
          (stoppedProcess N (τ n)) (stoppedProcess G (τ n)) :=
        IsCovariation.congr h𝓕 hStop.2 (hIg_stop n).symm
          (Indistinguishable.refl P (stoppedProcess N (τ n))) hGdouble
      have hpt : ∀ᵐ ω ∂P, ∀ t, stoppedProcess (fun t ω ↦ Ig t ω * N t ω - G t ω) (τ n) t ω =
          stoppedProcess Ig (τ n) t ω * stoppedProcess N (τ n) t ω -
            stoppedProcess G (τ n) t ω := by
        filter_upwards [] with ω t
        simp only [stoppedProcess]
      have hInd: Indistinguishable P
          (fun t ω ↦ stoppedProcess Ig (τ n) t ω * stoppedProcess N (τ n) t ω -
            stoppedProcess G (τ n) t ω)
          (stoppedProcess (fun t ω ↦ Ig t ω * N t ω - G t ω) (τ n)) := by
        filter_upwards [hpt] with ω hω t
        exact (hω t).symm
      exact IsLocalMartingale.congr_indistinguishable h𝓕 hCovIgStopped.isLocalMartingale hInd
    exact ⟨hGcont, hG0, hGvar, hXloc⟩
  obtain ⟨I', -, hI'reg, hIgI'⟩ :=
    exists_continuous_indistinguishable_of_ae h𝓕 hIg_ad hIg_cont (p := fun x ↦ x 0 = 0)
      (by rfl) hIg_zero
  exact ⟨I', IsStochasticIntegral.congr h𝓕 hIg_stoch hIgI', hI'reg⟩

end Reduced

end Uniqueness

end Kallenberg.Internal.StochasticCalculus
