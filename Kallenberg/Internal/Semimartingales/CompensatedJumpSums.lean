/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Semimartingales.DefinitionsDecomposition
public import Kallenberg.Internal.Semimartingales.FiniteVariationJumpParts
public import Kallenberg.Internal.Semimartingales.JumpPathDecomposition
public import Kallenberg.Internal.Semimartingales.SignedCompensatorTheory
public import Kallenberg.Internal.Semimartingales.VariationIntegrationByParts
public import Kallenberg.Internal.Semimartingales.LocallyIntegrableVariation
public import Kallenberg.Internal.Semimartingales.PredictableCovariationExistence
public import Kallenberg.Internal.Semimartingales.Predictability
public import Kallenberg.Internal.Semimartingales.StoppedPaths
public import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping

/-! # A local martingale of finite variation is a compensated sum of jumps

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.MartingaleParts`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
open Kallenberg.Internal.StochasticCalculus

universe u

namespace Kallenberg.Internal.Semimartingales

/-! ### Measurability of the jump part of an adapted process -/

section AdaptedJumpPart

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- A continuous cutoff of the identity, equal to `x` for `|x| ≥ 1 / m` and to `0` near `0`. -/
private noncomputable def jumpCutoff (m : ℕ) (x : ℝ) : ℝ :=
  x * min 1 (max (2 * (m : ℝ) * |x| - 1) 0)

private lemma continuous_jumpCutoff (m : ℕ) : Continuous (jumpCutoff m) := by
  unfold jumpCutoff
  have h1 : Continuous fun x : ℝ ↦ 2 * (m : ℝ) * |x| - 1 := by fun_prop
  have h2 : Continuous fun x : ℝ ↦ max (2 * (m : ℝ) * |x| - 1) 0 := h1.max continuous_const
  have h3 : Continuous fun x : ℝ ↦ min 1 (max (2 * (m : ℝ) * |x| - 1) 0) := continuous_const.min h2
  exact continuous_id.mul h3

private lemma jumpCutoff_eventually_zero (m : ℕ) : ∀ᶠ x in 𝓝 (0 : ℝ), jumpCutoff m x = 0 := by
  refine Metric.eventually_nhds_iff.2 ⟨1 / (2 * ((m : ℝ) + 1)), by positivity, ?_⟩
  intro x hx
  have habs : |x| < 1 / (2 * ((m : ℝ) + 1)) := by
    simpa [Real.dist_eq] using hx
  have hm0 : 2 * (m : ℝ) * |x| - 1 < 0 := by
    have hle : 2 * (m : ℝ) * |x| ≤ (m : ℝ) / ((m : ℝ) + 1) := by
      have hm : (0 : ℝ) ≤ 2 * (m : ℝ) := by positivity
      have h2 : 2 * (m : ℝ) * |x| ≤ 2 * (m : ℝ) * (1 / (2 * ((m : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left habs.le hm
      have h3 : 2 * (m : ℝ) * (1 / (2 * ((m : ℝ) + 1))) = (m : ℝ) / ((m : ℝ) + 1) := by
        field_simp
      linarith
    have hlt1 : (m : ℝ) / ((m : ℝ) + 1) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    linarith
  have hmax : max (2 * (m : ℝ) * |x| - 1) 0 = 0 := max_eq_right hm0.le
  have hmin : min 1 (max (2 * (m : ℝ) * |x| - 1) 0) = 0 := by rw [hmax, min_eq_right zero_le_one]
  simp [jumpCutoff, hmin]

private lemma abs_jumpCutoff_le (m : ℕ) (x : ℝ) : |jumpCutoff m x| ≤ |x| := by
  unfold jumpCutoff
  rw [abs_mul]
  have hnonneg : 0 ≤ min 1 (max (2 * (m : ℝ) * |x| - 1) 0) :=
    le_min zero_le_one (le_max_right _ _)
  have hle1 : min 1 (max (2 * (m : ℝ) * |x| - 1) 0) ≤ 1 := min_le_left _ _
  have habs_eq : |min 1 (max (2 * (m : ℝ) * |x| - 1) 0)| = min 1 (max (2 * (m : ℝ) * |x| - 1) 0) :=
    abs_of_nonneg hnonneg
  rw [habs_eq]
  calc |x| * min 1 (max (2 * (m : ℝ) * |x| - 1) 0)
      ≤ |x| * 1 := mul_le_mul_of_nonneg_left hle1 (abs_nonneg x)
    _ = |x| := mul_one |x|

private lemma tendsto_jumpCutoff (x : ℝ) :
    Tendsto (fun m : ℕ ↦ jumpCutoff m x) atTop (𝓝 x) := by
  by_cases hx : x = 0
  · subst hx
    have hzero : ∀ m : ℕ, jumpCutoff m 0 = 0 := by
      intro m
      simp [jumpCutoff]
    rw [show (fun m : ℕ ↦ jumpCutoff m 0) = fun _ ↦ (0 : ℝ) from funext hzero]
    exact tendsto_const_nhds
  · have hxpos : 0 < |x| := abs_pos.2 hx
    have hev : ∀ᶠ m : ℕ in atTop, jumpCutoff m x = x := by
      refine (eventually_ge_atTop (Nat.ceil (1 / |x|))).mono fun m hm ↦ ?_
      have h1 : 1 / |x| ≤ (m : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.2 hm)
      have h2 : 1 ≤ (m : ℝ) * |x| := by
        rw [div_le_iff₀ hxpos] at h1
        linarith
      have h3 : 1 ≤ 2 * (m : ℝ) * |x| - 1 := by linarith
      have h4 : min 1 (max (2 * (m : ℝ) * |x| - 1) 0) = 1 := by
        rw [min_eq_left]
        exact h3.trans (le_max_left _ _)
      simp [jumpCutoff, h4]
    exact tendsto_const_nhds.congr' (hev.mono fun m hm ↦ hm.symm)

/-- The jump part of an adapted, almost surely càdlàg process of almost surely locally finite
variation is adapted. -/
private lemma adapted_finiteVariationJumpPart (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ}
    (hXad : Adapted 𝓕 X) (hXcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω)
    (hXvar : ∀ᵐ ω ∂P, LocallyBoundedVariationOn (fun t ↦ X t ω) Set.univ) :
    Adapted 𝓕 (finiteVariationJumpPart X) := by
  intro t
  let Y : ℕ → Ω → ℝ := fun m ω ↦
    ∑' s : Set.Iic t, jumpCutoff m (pathJump (fun r : ℝ≥0 ↦ X r ω) (s : ℝ≥0))
  have hYmeas : ∀ m, Measurable[𝓕 t] (Y m) := fun m ↦
    (adapted_tsum_comp_pathJump h𝓕 hXad hXcad (continuous_jumpCutoff m)
      (jumpCutoff_eventually_zero m)).1 t
  have hYtend : ∀ᵐ ω ∂P, Tendsto (fun m ↦ Y m ω) atTop (𝓝 (finiteVariationJumpPart X t ω)) := by
    filter_upwards [hXcad, hXvar] with ω hcadω hvarω
    have hrc : IsRightContinuous (fun r ↦ X r ω) := hcadω.isRightContinuous
    have hsumm : Summable fun s : Set.Iic t ↦ |pathJump (fun r ↦ X r ω) (s : ℝ≥0)| :=
      summable_abs_pathJump hvarω hrc t
    have h1 := tendsto_tsum_of_dominated_convergence
      (f := fun m (s : Set.Iic t) ↦ jumpCutoff m (pathJump (fun r ↦ X r ω) (s : ℝ≥0)))
      (g := fun s : Set.Iic t ↦ pathJump (fun r ↦ X r ω) (s : ℝ≥0))
      (bound := fun s : Set.Iic t ↦ |pathJump (fun r ↦ X r ω) (s : ℝ≥0)|)
      hsumm (fun s ↦ tendsto_jumpCutoff _) (Eventually.of_forall fun m s ↦ by
        simpa [Real.norm_eq_abs] using abs_jumpCutoff_le m (pathJump (fun r ↦ X r ω) (s : ℝ≥0)))
    simpa only [finiteVariationJumpPart, Y] using h1
  let Z : Ω → ℝ := fun ω ↦ liminf (fun m ↦ Y m ω) atTop
  have hZmeas : Measurable[𝓕 t] Z := Measurable.liminf hYmeas
  have hZeq : finiteVariationJumpPart X t =ᵐ[P] Z := by
    filter_upwards [hYtend] with ω hω
    exact hω.liminf_eq.symm
  exact measurable_of_ae_eq_of_measurable h𝓕 hZmeas hZeq

end AdaptedJumpPart

/-! ### The main theorem -/

section Main

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- [kallenberg2021], before Theorem 20.14: a regular local martingale `M` of locally finite
variation is a compensated sum of jumps: with `A_t = ∑_{s ≤ t} ΔM_s`, the variation of `A` is
locally integrable, and `M = M_0 + A - B`, where `B` is the compensator of `A`. -/
theorem indistinguishable_finiteVariationJumpPart_sub_of_isSignedCompensator (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalMartingale 𝓕 P M) (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω) (hfv : HasLocallyFiniteVariation P M) :
    HasLocallyIntegrableVariation 𝓕 P (finiteVariationJumpPart M) ∧
      (∃ B : ℝ≥0 → Ω → ℝ, IsSignedCompensator 𝓕 P (finiteVariationJumpPart M) B) ∧
      ∀ B : ℝ≥0 → Ω → ℝ, IsSignedCompensator 𝓕 P (finiteVariationJumpPart M) B →
        Indistinguishable P M fun t ω ↦ M 0 ω + finiteVariationJumpPart M t ω - B t ω := by
  -- Replace `M` by an indistinguishable process with all path properties for every `ω`.
  obtain ⟨N, hNad, hNp, hMN⟩ := exists_indistinguishable_of_ae (E := ℝ) h𝓕 hM.stronglyAdapted
    (p := fun x ↦ IsCadlag x ∧ LocallyBoundedVariationOn x Set.univ)
    ⟨IsCadlag.const, locallyBoundedVariationOn_zero⟩
    (by filter_upwards [hcad, hfv] with ω h1 h2 using ⟨h1, h2⟩)
  have hNcad : ∀ ω, IsCadlag fun t ↦ N t ω := fun ω ↦ (hNp ω).1
  have hNvar : ∀ ω, LocallyBoundedVariationOn (fun t ↦ N t ω) Set.univ := fun ω ↦ (hNp ω).2
  have hNlm : IsLocalMartingale 𝓕 P N := IsLocalMartingale.congr_indistinguishable h𝓕 hM hMN
  have hNad' : Adapted 𝓕 N := fun t ↦ (hNad t).measurable
  let A : ℝ≥0 → Ω → ℝ := finiteVariationJumpPart N
  let C : ℝ≥0 → Ω → ℝ := finiteVariationContinuousPart N
  let B : ℝ≥0 → Ω → ℝ := fun t ω ↦ N 0 ω - C t ω
  -- Path properties of `A` and `C` for every `ω`.
  have hAdecomp : ∀ ω t, N t ω = C t ω + A t ω := fun ω t ↦
    (isCadlag_finiteVariationJumpPart_and_pathJump_eq (hNvar ω) (hNcad ω).isRightContinuous).1 t
  have hAcad : ∀ ω, IsCadlag fun t ↦ A t ω := fun ω ↦
    (isCadlag_finiteVariationJumpPart_and_pathJump_eq (hNvar ω) (hNcad ω).isRightContinuous).2.1
  have hAjump : ∀ ω t, pathJump (fun s ↦ A s ω) t = pathJump (fun s ↦ N s ω) t := fun ω t ↦
    (isCadlag_finiteVariationJumpPart_and_pathJump_eq (hNvar ω) (hNcad ω).isRightContinuous).2.2.1 t
  have hNcCont : ∀ ω, Continuous fun t ↦ C t ω := fun ω ↦
    (continuous_finiteVariationContinuousPart_and_pathIntegral_eq_add_tsum (hNvar ω)
      (hNcad ω).isRightContinuous).2.1
  have hNc0 : ∀ ω, C 0 ω = N 0 ω := fun ω ↦
    (continuous_finiteVariationContinuousPart_and_pathIntegral_eq_add_tsum (hNvar ω)
      (hNcad ω).isRightContinuous).2.2.1
  have hNcVar : ∀ ω, LocallyBoundedVariationOn (fun t ↦ C t ω) Set.univ := fun ω ↦
    (continuous_finiteVariationContinuousPart_and_pathIntegral_eq_add_tsum (hNvar ω)
      (hNcad ω).isRightContinuous).2.2.2.1
  have hAvar : ∀ ω, LocallyBoundedVariationOn (fun t ↦ A t ω) Set.univ := fun ω ↦ by
    have h1 := locallyBoundedVariationOn_add (hNvar ω) (locallyBoundedVariationOn_const_mul (hNcVar ω) (-1))
    convert h1 using 2 with t
    have h := hAdecomp ω t
    linarith
  -- Adaptedness of `A`.
  have hAadapted : Adapted 𝓕 A :=
    adapted_finiteVariationJumpPart h𝓕 hNad' (.of_forall hNcad) (.of_forall hNvar)
  -- Local integrability of the variation of `A` and of `B`.
  have hAliv : HasLocallyIntegrableVariation 𝓕 P A := by
    refine hasLocallyIntegrableVariation_of_abs_pathJump_le h𝓕 hAadapted (.of_forall hAcad)
      (.of_forall hAvar) hNlm (.of_forall hNcad) (ProbabilityTheory.isLocalizingSequence_const_top 𝓕 P)
      (C := fun _ ↦ 1) ?_
    filter_upwards with ω n t _ _
    rw [hAjump ω t]
    linarith
  have hBN_cont : ∀ ω, Continuous fun t ↦ B t ω := fun ω ↦
    continuous_const.sub (hNcCont ω)
  have hBN_ad : Adapted 𝓕 B := by
    intro t
    have hN_t : Measurable[𝓕 t] (fun ω ↦ N t ω) := (hNad t).measurable
    have hA_t : Measurable[𝓕 t] (fun ω ↦ A t ω) := hAadapted t
    have hN0_t : Measurable[𝓕 t] (fun ω ↦ N 0 ω) :=
      (hNad 0).measurable.mono (𝓕.mono zero_le) le_rfl
    have hfun : (fun ω ↦ B t ω) = fun ω ↦ N 0 ω - (N t ω - A t ω) := by
      funext ω
      rfl
    change Measurable[𝓕 t] (fun ω ↦ B t ω)
    rw [hfun]
    exact hN0_t.sub (hN_t.sub hA_t)
  have hBN_var : HasLocallyFiniteVariation P B := .of_forall fun ω ↦ by
    have hconst : LocallyBoundedVariationOn (fun t : ℝ≥0 ↦ N 0 ω) Set.univ :=
      locallyBoundedVariationOn_of_monotone monotone_const
    have hneg := locallyBoundedVariationOn_const_mul (hNcVar ω) (-1)
    have hsum := locallyBoundedVariationOn_add hconst hneg
    convert hsum using 2 with t
    simp only [B, C]
    ring
  have hBliv : HasLocallyIntegrableVariation 𝓕 P B := by
    refine hasLocallyIntegrableVariation_of_abs_pathJump_le h𝓕 hBN_ad (.of_forall fun ω ↦ (hBN_cont ω).isCadlag)
      hBN_var hNlm (.of_forall hNcad) (ProbabilityTheory.isLocalizingSequence_const_top 𝓕 P) (C := fun _ ↦ 0) ?_
    filter_upwards [show ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω from .of_forall hBN_cont] with ω hω n t _ _
    have hzero : pathJump (fun s ↦ B s ω) t = 0 := by
      have h : pathJump (fun s ↦ B s ω) t = B t ω - Function.leftLim (fun s ↦ B s ω) t := rfl
      rw [h, (hω.continuousAt.continuousWithinAt.leftLim_eq)]  -- leftLim = B t
      ring
    rw [hzero, abs_zero]
    simp
  -- `B` is strongly predictable.
  have hBN_strong : StronglyAdapted 𝓕 B := fun t ↦ (hBN_ad t).stronglyMeasurable
  have hBpred : IsStronglyPredictable 𝓕 B :=
    Kallenberg.Internal.Compensator.isStronglyPredictable_of_isLeftContinuous hBN_strong
      fun ω ↦ (hBN_cont ω).isLeftContinuous
  have hBN_cad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ B t ω := .of_forall fun ω ↦ (hBN_cont ω).isCadlag
  have hBN_zero : ∀ᵐ ω ∂P, B 0 ω = 0 := .of_forall fun ω ↦ by
    simp [B, hNc0 ω]
  -- `A - B = N - N_0`.
  have hBN_lm : IsLocalMartingale 𝓕 P fun t ω ↦ A t ω - B t ω := by
    have hsub := IsLocalMartingale.sub_initial hNlm
    refine IsLocalMartingale.congr_indistinguishable h𝓕 hsub (Eventually.of_forall fun ω t ↦ ?_)
    have h := hAdecomp ω t
    simp only [B, C] at h ⊢
    linarith
  have hBsc : IsSignedCompensator 𝓕 P A B :=
    ⟨.of_forall hAcad, ⟨B, hBpred, Indistinguishable.refl P B⟩, hBN_cad, hBN_zero, hBliv, hBN_lm⟩
  -- Transfer the results back to `M`.
  have hA_indist : Indistinguishable P (finiteVariationJumpPart M) (finiteVariationJumpPart N) :=
    (indistinguishable_finiteVariationJumpPart_and_continuousPart hMN).1
  have hC_indist : Indistinguishable P (finiteVariationContinuousPart M) (finiteVariationContinuousPart N) :=
    (indistinguishable_finiteVariationJumpPart_and_continuousPart hMN).2
  let BM : ℝ≥0 → Ω → ℝ := fun t ω ↦ M 0 ω - finiteVariationContinuousPart M t ω
  have hBM_indist : Indistinguishable P BM B := by
    filter_upwards [hMN, hC_indist] with ω hMNω hCω t
    have h0 : M 0 ω = N 0 ω := hMNω 0
    simp only [BM, B, C, h0, hCω t]
  have hA_M_liv : HasLocallyIntegrableVariation 𝓕 P (finiteVariationJumpPart M) :=
    hasLocallyIntegrableVariation_congr hAliv hA_indist.symm
  have hBM_sc : IsSignedCompensator 𝓕 P (finiteVariationJumpPart M) BM :=
    IsSignedCompensator.congr h𝓕 hBsc hA_indist.symm hBM_indist.symm
  refine ⟨hA_M_liv, ⟨BM, hBM_sc⟩, fun B' hB' ↦ ?_⟩
  have hB'B : Indistinguishable P BM B' :=
    indistinguishable_of_isSignedCompensator h𝓕 hBM_sc hB'
  filter_upwards [hMN, hA_indist, hC_indist, hB'B] with ω hMNω hAω hCω hBω t
  -- Rewrite everything at `ω`.
  have h0 : M 0 ω = N 0 ω := hMNω 0
  have hdecomp := hAdecomp ω t
  rw [hMNω t, ← hBω t]
  simp only [BM, C] at hBω hdecomp ⊢
  rw [h0]
  have hAA : finiteVariationJumpPart M t ω = finiteVariationJumpPart N t ω := hAω t
  have hCC : finiteVariationContinuousPart M t ω = finiteVariationContinuousPart N t ω := hCω t
  rw [hAA, hCC, hdecomp]
  ring

end Main

/-! ### Public lemmas for the continuous martingale part -/

section PublicLemmaTwo

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

omit [𝓕.IsRightContinuous] in
/-- A local martingale with almost surely right-continuous paths whose values are almost surely
bounded by an integrable function is a martingale. -/
private lemma martingale_of_isLocalMartingale_of_ae_norm_le
    (h𝓕 : 𝓕.IsCompleteFor P) {L : ℝ≥0 → Ω → ℝ}
    (hL : IsLocalMartingale 𝓕 P L) (hLrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ L t ω)
    {G : Ω → ℝ} (hG : Integrable G P) (hbound : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ‖L t ω‖ ≤ G ω) :
    Martingale L 𝓕 P := by
  obtain ⟨τ, hτ, hmart⟩ := hL.exists_localizing
  have hL0_int : Integrable (L 0) P :=
    hG.mono' ((hL.stronglyAdapted 0).mono (𝓕.le 0)).aestronglyMeasurable (by
      filter_upwards [hbound] with ω hω
      simpa using hω 0)
  have hstop_mart : ∀ n : ℕ, Martingale (stoppedProcess L (τ n)) 𝓕 P := by
    intro n
    have hconst : Martingale (fun _ : ℝ≥0 => L 0) 𝓕 P :=
      martingale_const_fun 𝓕 P (hL.stronglyAdapted 0) hL0_int
    refine (hmart n |>.add hconst).congr ?_ ?_
    · exact stronglyAdapted_stoppedProcess_of_rc h𝓕 hL.stronglyAdapted
        hLrc (hτ.isStoppingTime n)
    · intro t
      filter_upwards with ω
      simp
  refine ⟨hL.stronglyAdapted, fun i j hij => ?_⟩
  have hli_int : Integrable (L i) P :=
    hG.mono' ((hL.stronglyAdapted i).mono (𝓕.le i)).aestronglyMeasurable (by
      filter_upwards [hbound] with ω hω
      exact hω i)
  have hbound_fs : ∀ n : ℕ, ∀ᵐ ω ∂P, ‖stoppedProcess L (τ n) j ω‖ ≤ G ω := by
    intro n
    filter_upwards [hbound] with ω hω
    exact hω _
  have hbound_gs : ∀ n : ℕ, ∀ᵐ ω ∂P, ‖stoppedProcess L (τ n) i ω‖ ≤ G ω := by
    intro n
    filter_upwards [hbound] with ω hω
    exact hω _
  have hfs_int : ∀ n : ℕ, Integrable (stoppedProcess L (τ n) j) P :=
    fun n => (hstop_mart n).integrable j
  have hgs_int : ∀ n : ℕ, Integrable (stoppedProcess L (τ n) i) P :=
    fun n => (hstop_mart n).integrable i
  have hfs_tend : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => stoppedProcess L (τ n) j ω) atTop (𝓝 (L j ω)) := by
    filter_upwards [hτ.tendsto_top] with ω hω
    refine tendsto_const_nhds.congr' ?_
    have hlt := hω.eventually (Ioi_mem_nhds (WithTop.coe_lt_top j))
    filter_upwards [hlt] with n hn
    exact (stoppedProcess_eq_of_le (le_of_lt hn)).symm
  have hgs_tend : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => stoppedProcess L (τ n) i ω) atTop (𝓝 (L i ω)) := by
    filter_upwards [hτ.tendsto_top] with ω hω
    refine tendsto_const_nhds.congr' ?_
    have hlt := hω.eventually (Ioi_mem_nhds (WithTop.coe_lt_top i))
    filter_upwards [hlt] with n hn
    exact (stoppedProcess_eq_of_le (le_of_lt hn)).symm
  have hfg : ∀ n : ℕ, P[stoppedProcess L (τ n) j | 𝓕 i] =ᵐ[P] P[stoppedProcess L (τ n) i | 𝓕 i] := by
    intro n
    exact ((hstop_mart n).condExp_ae_eq hij).trans
      (EventuallyEq.of_eq (condExp_of_stronglyMeasurable (𝓕.le i)
        ((hstop_mart n).stronglyMeasurable i) ((hstop_mart n).integrable i))).symm
  have hcond := tendsto_condExp_unique (μ := P) (m := 𝓕 i)
    (fun n : ℕ => stoppedProcess L (τ n) j) (fun n : ℕ => stoppedProcess L (τ n) i)
    (L j) (L i) hfs_int hgs_int hfs_tend hgs_tend G hG G hG hbound_fs hbound_gs hfg
  exact hcond.trans (EventuallyEq.of_eq (condExp_of_stronglyMeasurable (𝓕.le i)
    (hL.stronglyAdapted i) hli_int))

/-- Step for [kallenberg2021], Theorem 20.14 (the continuous martingale part): a regular local
martingale `D` starting at `0` whose optional covariation `Q = [D]` has an integrable terminal
value is a martingale bounded in `L²`, and `E sup_t D_t² ≤ 4 E [D]_∞`. -/
theorem isL2BoundedMartingale_and_lintegral_totalSup_sq_le_four_mul_optionalCovariation
    (h𝓕 : 𝓕.IsCompleteFor P) {D Q : ℝ≥0 → Ω → ℝ}
    (hD : IsLocalMartingale 𝓕 P D) (hD0 : ∀ᵐ ω ∂P, D 0 ω = 0)
    (hDcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ D t ω)
    (hQ : IsOptionalCovariation 𝓕 P D D Q)
    (hQint : ∫⁻ ω, (⨆ t : ℝ≥0, ENNReal.ofReal (Q t ω)) ∂P < ∞) :
    IsL2BoundedMartingale 𝓕 P D ∧
      ∫⁻ ω, (totalSup D ω) ^ 2 ∂P ≤ 4 * ∫⁻ ω, (⨆ t : ℝ≥0, ENNReal.ofReal (Q t ω)) ∂P := by
  classical
  let TQ : Ω → ℝ≥0∞ := fun ω ↦ ⨆ t : ℝ≥0, ENNReal.ofReal (Q t ω)
  let M : ℝ≥0 → Ω → ℝ := fun t ω ↦ D t ω ^ 2 - Q t ω
  have hQkeep : IsOptionalCovariation 𝓕 P D D Q := hQ
  obtain ⟨I, J, hI, hJ, hQeq⟩ := hQ
  have hDsem : IsSemimartingale 𝓕 P D :=
    (isSemimartingale_of_isLocalMartingale_and_linear h𝓕).1 D hD hDcad
  obtain ⟨hQad, hQcad, hQ0, -⟩ := (exists_isOptionalCovariation_and_unique h𝓕 hDsem hDsem).2.2 Q hQkeep
  have hQmono : ∀ᵐ ω ∂P, Monotone fun t ↦ Q t ω :=
    ae_monotone_of_isOptionalCovariation_self h𝓕 hQkeep
  have hQeqI : Indistinguishable P Q fun t ω ↦ D t ω ^ 2 - D 0 ω ^ 2 - 2 * I t ω :=
    (isOptionalCovariation_self_iff h𝓕 hI Q).1 hQkeep
  have hIlm : IsLocalMartingale 𝓕 P I := isLocalMartingale_predictableIntegral h𝓕 hD hI
  have hMlm : IsLocalMartingale 𝓕 P M := by
    have h2I : IsLocalMartingale 𝓕 P fun t ω ↦ 2 * I t ω := IsLocalMartingale.const_mul hIlm 2
    have hind : Indistinguishable P M (fun t ω ↦ 2 * I t ω) := by
      filter_upwards [hQeqI, hD0] with ω hq h0 t
      have h := hq t
      rw [h0, zero_pow two_ne_zero, sub_zero] at h
      simp only [M]
      linarith
    exact IsLocalMartingale.congr_indistinguishable h𝓕 h2I hind.symm
  have hMcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω := by
    filter_upwards [hDcad, hQcad] with ω h1 h2
    have hsq : IsCadlag fun t ↦ D t ω ^ 2 :=
      h1.continuous_comp (g := fun x : ℝ ↦ x ^ 2) (by fun_prop)
    have hfun : ((fun t ↦ D t ω ^ 2) - fun t ↦ Q t ω) = fun t ↦ D t ω ^ 2 - Q t ω := by
      funext t; simp only [Pi.sub_apply]
    have hsub := hsq.sub h2
    rw [hfun] at hsub
    exact hsub
  obtain ⟨ρ, hρ, hρmart⟩ := hD.exists_localizing
  obtain ⟨τ, hτ, hτmart⟩ := hMlm.exists_localizing
  have hM0 : ∀ᵐ ω ∂P, M 0 ω = 0 := by
    filter_upwards [hD0, hQ0] with ω hD0ω hQ0ω
    simp [M, hD0ω, hQ0ω]
  have hD_stopped_mart (k : ℕ) : Martingale (stoppedProcess D (ρ k)) 𝓕 P := by
    refine Martingale.congr_ae h𝓕 (hρmart k) ?_
    intro t
    filter_upwards [hD0] with ω h0
    simp [h0]
  have hρ_rightContinuous (k : ℕ) :
      ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ stoppedProcess D (ρ k) t ω := by
    filter_upwards [hDcad] with ω hω
    simpa only [stoppedProcess] using (isCadlag_stoppedPath hω).isRightContinuous
  have hM_stopped_mart (n : ℕ) : Martingale (stoppedProcess M (τ n)) 𝓕 P := by
    refine Martingale.congr_ae h𝓕 (hτmart n) ?_
    intro t
    filter_upwards [hM0] with ω h0
    simp [h0]
  have hM_rightContinuous (n : ℕ) :
      ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ stoppedProcess M (τ n) t ω := by
    filter_upwards [hMcad] with ω hω
    simpa only [stoppedProcess] using (isCadlag_stoppedPath hω).isRightContinuous
  -- Bound the second moments of `D^{ρ k}` by `E [D]_∞`.
  have hbound_stopped (k : ℕ) (t : ℝ≥0) :
      ∫⁻ ω, ENNReal.ofReal ((stoppedProcess D (ρ k) t ω) ^ 2) ∂P ≤ ∫⁻ ω, TQ ω ∂P := by
    let η : ℕ → Ω → WithTop ℝ≥0 := fun n ω ↦ ρ k ω ⊓ τ n ω
    have hη_st (n : ℕ) : IsStoppingTime 𝓕 (η n) :=
      (hρ.isStoppingTime k).min (hτ.isStoppingTime n)
    have hη_le_ρ : ∀ n ω, η n ω ≤ ρ k ω := fun n ω ↦ inf_le_left
    have hη_le_τ : ∀ n ω, η n ω ≤ τ n ω := fun n ω ↦ inf_le_right
    have hη_tend : ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
        min (t : WithTop ℝ≥0) (η n ω) = min (t : WithTop ℝ≥0) (ρ k ω) := by
      filter_upwards [hτ.tendsto_top] with ω hωtop
      by_cases htop : ρ k ω = ⊤
      · filter_upwards [hωtop.eventually (Ioi_mem_nhds (WithTop.coe_lt_top t))] with n hn
        have hη : η n ω = τ n ω := by simp [η, htop]
        rw [hη, min_eq_left (le_of_lt hn), htop, min_eq_left le_top]
      · have hlt : ρ k ω < ⊤ := lt_top_iff_ne_top.2 htop
        filter_upwards [hωtop.eventually (Ioi_mem_nhds hlt)] with n hn
        have hη : η n ω = ρ k ω := inf_eq_left.mpr hn.le
        rw [hη]
    have hDη_mart (n : ℕ) : Martingale (stoppedProcess D (η n)) 𝓕 P := by
      have h1 := martingale_stoppedProcess_of_rc h𝓕 (hD_stopped_mart k)
        (hρ_rightContinuous k) (hη_st n)
      have hinf : (η n ⊓ ρ k) = η n := by
        funext ω; exact inf_eq_left.mpr (hη_le_ρ n ω)
      simpa only [stoppedProcess_stoppedProcess, hinf] using h1
    have hMη_mart (n : ℕ) : Martingale (stoppedProcess M (η n)) 𝓕 P := by
      have h1 := martingale_stoppedProcess_of_rc h𝓕 (hM_stopped_mart n)
        (hM_rightContinuous n) (hρ.isStoppingTime k)
      rw [stoppedProcess_stoppedProcess] at h1
      exact h1
    have hQη_st (n : ℕ) : StronglyAdapted 𝓕 (stoppedProcess Q (η n)) :=
      stronglyAdapted_stoppedProcess_of_rc h𝓕 (fun s ↦ (hQad s).stronglyMeasurable)
        (hQcad.mono fun ω h ↦ h.isRightContinuous) (hη_st n)
    have hQη_nn (n : ℕ) : ∀ᵐ ω ∂P, 0 ≤ stoppedProcess Q (η n) t ω := by
      filter_upwards [hQ0, hQmono] with ω h0 hm
      have hle : Q 0 ω ≤ Q ((min (t : WithTop ℝ≥0) (η n ω)).untopA) ω :=
        hm (zero_le : (0 : ℝ≥0) ≤ _)
      rw [h0] at hle
      simpa only [stoppedProcess, Pi.zero_apply] using hle
    have hQη_int (n : ℕ) :
        Integrable (fun ω ↦ stoppedProcess Q (η n) t ω) P := by
      have hfin : HasFiniteIntegral (fun ω ↦ stoppedProcess Q (η n) t ω) P := by
        refine lt_of_le_of_lt (lintegral_mono_ae ?_) hQint
        filter_upwards [hQη_nn n] with ω hω
        rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg hω]
        simp only [stoppedProcess]
        exact le_iSup (fun s : ℝ≥0 ↦ ENNReal.ofReal (Q s ω)) _
      exact ⟨((hQη_st n t).mono (𝓕.le t)).measurable.aestronglyMeasurable, hfin⟩
    have hDη_key (n : ℕ) :
        ∫⁻ ω, ENNReal.ofReal ((stoppedProcess D (η n) t ω) ^ 2) ∂P =
          ∫⁻ ω, ENNReal.ofReal (stoppedProcess Q (η n) t ω) ∂P := by
      have hpt : ∀ ω, stoppedProcess M (η n) t ω =
          (stoppedProcess D (η n) t ω) ^ 2 - stoppedProcess Q (η n) t ω := by
        intro ω
        simp only [M, stoppedProcess]
      have hMint_zero : ∫ ω, stoppedProcess M (η n) t ω ∂P = 0 := by
        have hset := (hMη_mart n).setIntegral_eq (i := 0) (j := t) (zero_le (a := t)) MeasurableSet.univ
        simp only [setIntegral_univ] at hset
        rw [← hset]
        have hzero0 : ∀ᵐ ω ∂P, stoppedProcess M (η n) 0 ω = 0 := by
          filter_upwards [hM0] with ω h0
          simpa [stoppedProcess] using h0
        rw [integral_congr_ae hzero0]
        simp
      have hDη_sq_int : Integrable (fun ω ↦ (stoppedProcess D (η n) t ω) ^ 2) P := by
        have hsum : Integrable (fun ω ↦ stoppedProcess M (η n) t ω + stoppedProcess Q (η n) t ω) P :=
          ((hMη_mart n).integrable t).add (hQη_int n)
        refine hsum.congr ?_
        filter_upwards [] with ω
        rw [hpt ω]
        ring
      have hreal : ∫ ω, (stoppedProcess D (η n) t ω) ^ 2 ∂P =
          ∫ ω, stoppedProcess Q (η n) t ω ∂P := by
        have hsum : ∫ ω, (stoppedProcess D (η n) t ω) ^ 2 ∂P =
            ∫ ω, (stoppedProcess M (η n) t ω + stoppedProcess Q (η n) t ω) ∂P := by
          refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
          change (stoppedProcess D (η n) t ω) ^ 2 =
            stoppedProcess M (η n) t ω + stoppedProcess Q (η n) t ω
          rw [hpt ω]
          ring
        rw [hsum, integral_add ((hMη_mart n).integrable t) (hQη_int n), hMint_zero, zero_add]
      rw [← ofReal_integral_eq_lintegral_ofReal hDη_sq_int (Eventually.of_forall fun ω ↦ sq_nonneg _),
        ← ofReal_integral_eq_lintegral_ofReal (hQη_int n) (hQη_nn n), hreal]
    have hη_bound (n : ℕ) :
        ∫⁻ ω, ENNReal.ofReal ((stoppedProcess D (η n) t ω) ^ 2) ∂P ≤ ∫⁻ ω, TQ ω ∂P := by
      rw [hDη_key n]
      refine lintegral_mono fun ω ↦ ?_
      simp only [stoppedProcess]
      exact le_iSup (fun s : ℝ≥0 ↦ ENNReal.ofReal (Q s ω)) _
    -- Pass to the limit `n → ∞` with Fatou's lemma.
    have hliminf_eq : (fun ω ↦ ENNReal.ofReal ((stoppedProcess D (ρ k) t ω) ^ 2)) =ᵐ[P]
        fun ω ↦ liminf (fun n ↦ ENNReal.ofReal ((stoppedProcess D (η n) t ω) ^ 2)) atTop := by
      filter_upwards [hη_tend] with ω hω
      have htend : Tendsto (fun n ↦ ENNReal.ofReal ((stoppedProcess D (η n) t ω) ^ 2)) atTop
          (𝓝 (ENNReal.ofReal ((stoppedProcess D (ρ k) t ω) ^ 2))) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hω] with n hn
        simp only [stoppedProcess, hn]
      exact htend.liminf_eq.symm
    have hmeas (n : ℕ) :
        AEMeasurable (fun ω ↦ ENNReal.ofReal ((stoppedProcess D (η n) t ω) ^ 2)) P := by
      have hst : StronglyAdapted 𝓕 (stoppedProcess D (η n)) :=
        stronglyAdapted_stoppedProcess_of_rc h𝓕 hD.stronglyAdapted
          (hDcad.mono fun ω h ↦ h.isRightContinuous) (hη_st n)
      exact (Measurable.ennreal_ofReal (((hst t).mono (𝓕.le t)).measurable.pow_const 2)).aemeasurable
    have hbdd : IsBoundedUnder (fun x1 x2 : ℝ≥0∞ ↦ x2 ≤ x1) atTop
        (fun n ↦ ∫⁻ ω, ENNReal.ofReal ((stoppedProcess D (η n) t ω) ^ 2) ∂P) :=
      ⟨0, Eventually.of_forall fun n ↦ zero_le⟩
    calc ∫⁻ ω, ENNReal.ofReal ((stoppedProcess D (ρ k) t ω) ^ 2) ∂P
        = ∫⁻ ω, liminf (fun n ↦ ENNReal.ofReal ((stoppedProcess D (η n) t ω) ^ 2)) atTop ∂P :=
            lintegral_congr_ae hliminf_eq
      _ ≤ liminf (fun n ↦ ∫⁻ ω, ENNReal.ofReal ((stoppedProcess D (η n) t ω) ^ 2) ∂P) atTop :=
            lintegral_liminf_le' hmeas
      _ ≤ ∫⁻ ω, TQ ω ∂P :=
            Filter.liminf_le_of_frequently_le (Frequently.of_forall hη_bound) hbdd
  -- Doob's maximal inequality for `D^{ρ k}`.
  have hL2_k (k : ℕ) : IsL2BoundedMartingale 𝓕 P (stoppedProcess D (ρ k)) := by
    refine ⟨hD_stopped_mart k, ?_, ?_⟩
    · filter_upwards [hDcad] with ω hω
      simpa only [stoppedProcess] using isCadlag_stoppedPath hω
    · let C : ℝ≥0∞ := (∫⁻ ω, TQ ω ∂P) ^ (1 / 2 : ℝ)
      have hC_lt_top : C < ∞ := ENNReal.rpow_lt_top_of_nonneg (by norm_num) hQint.ne
      refine lt_of_le_of_lt (iSup_le fun t ↦ ?_) hC_lt_top
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (p := (2 : ℝ≥0∞)) (μ := P)
        (f := stoppedProcess D (ρ k) t) (by norm_num) (by norm_num)
        (((hD_stopped_mart k).stronglyMeasurable t).measurable.mono (𝓕.le t) le_rfl).aestronglyMeasurable]
      refine ENNReal.rpow_le_rpow ?_ (by norm_num)
      rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num]
      calc ∫⁻ ω, ‖stoppedProcess D (ρ k) t ω‖ₑ ^ (2 : ℝ) ∂P
          = ∫⁻ ω, ENNReal.ofReal ((stoppedProcess D (ρ k) t ω) ^ 2) ∂P := by
              refine lintegral_congr fun ω ↦ ?_
              rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
                Real.rpow_two, sq_abs]
        _ ≤ ∫⁻ ω, TQ ω ∂P := hbound_stopped k t
  have hDoob_k (k : ℕ) :
      ∫⁻ ω, (totalSup (stoppedProcess D (ρ k)) ω) ^ 2 ∂P ≤ 4 * ∫⁻ ω, TQ ω ∂P := by
    have hD := eLpNorm_totalSup_le_two_mul_of_isL2BoundedMartingale (hL2_k k)
    let C : ℝ≥0∞ := (∫⁻ ω, TQ ω ∂P) ^ (1 / 2 : ℝ)
    have hC_le (t : ℝ≥0) : eLpNorm (stoppedProcess D (ρ k) t) 2 P ≤ C := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (p := (2 : ℝ≥0∞)) (μ := P)
        (f := stoppedProcess D (ρ k) t) (by norm_num) (by norm_num)
        (((hD_stopped_mart k).stronglyMeasurable t).measurable.mono (𝓕.le t) le_rfl).aestronglyMeasurable]
      refine ENNReal.rpow_le_rpow ?_ (by norm_num)
      rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num]
      calc ∫⁻ ω, ‖stoppedProcess D (ρ k) t ω‖ₑ ^ (2 : ℝ) ∂P
          = ∫⁻ ω, ENNReal.ofReal ((stoppedProcess D (ρ k) t ω) ^ 2) ∂P := by
              refine lintegral_congr fun ω ↦ ?_
              rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
                Real.rpow_two, sq_abs]
        _ ≤ ∫⁻ ω, TQ ω ∂P := hbound_stopped k t
    have hD' : eLpNorm (totalSup (stoppedProcess D (ρ k))) 2 P ≤ 2 * C :=
      hD.trans (mul_le_mul_of_nonneg_left (iSup_le hC_le) (by positivity))
    have hMeasT : AEMeasurable (fun ω ↦ totalSup (stoppedProcess D (ρ k)) ω) P := by
      have hrat : (fun ω ↦ totalSup (stoppedProcess D (ρ k)) ω) =ᵐ[P]
          fun ω ↦ ⨆ q : ℚ≥0, ‖stoppedProcess D (ρ k) (q : ℝ≥0) ω‖ₑ := by
        filter_upwards [hρ_rightContinuous k] with ω hrc
        exact totalSup_eq_iSup_rat (stoppedProcess D (ρ k)) ω hrc
      refine (aemeasurable_congr hrat).2 ?_
      exact (Measurable.iSup fun q : ℚ≥0 ↦
        (((hD_stopped_mart k).stronglyMeasurable (q : ℝ≥0)).measurable.mono (𝓕.le _) le_rfl).enorm).aemeasurable
    have hsq : ∫⁻ ω, (totalSup (stoppedProcess D (ρ k)) ω) ^ 2 ∂P =
        (eLpNorm (totalSup (stoppedProcess D (ρ k))) 2 P) ^ (2 : ℝ) := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (p := (2 : ℝ≥0∞)) (μ := P)
        (f := fun ω ↦ totalSup (stoppedProcess D (ρ k)) ω) (by norm_num) (by norm_num)
        hMeasT.aestronglyMeasurable]
      simp only [enorm_eq_self]
      rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num, ← ENNReal.rpow_mul]
      norm_num
    have hrhs : (2 * C) ^ (2 : ℝ) = 4 * ∫⁻ ω, TQ ω ∂P := by
      simp only [C]
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
      have h2 : (2 : ℝ≥0∞) ^ (2 : ℝ) = 4 := by
        rw [ENNReal.rpow_two]; norm_num
      rw [h2, ← ENNReal.rpow_mul]
      norm_num
    calc ∫⁻ ω, (totalSup (stoppedProcess D (ρ k)) ω) ^ 2 ∂P
        = (eLpNorm (totalSup (stoppedProcess D (ρ k))) 2 P) ^ (2 : ℝ) := hsq
      _ ≤ (2 * C) ^ (2 : ℝ) := ENNReal.rpow_le_rpow hD' (by norm_num)
      _ = 4 * ∫⁻ ω, TQ ω ∂P := hrhs
  -- Let `k → ∞`.
  have hsup_bound :
      ∫⁻ ω, (totalSup D ω) ^ 2 ∂P ≤ 4 * ∫⁻ ω, TQ ω ∂P := by
    have hmono_ae : ∀ᵐ ω ∂P, Monotone fun k : ℕ ↦
        (totalSup (stoppedProcess D (ρ k)) ω) ^ 2 := by
      filter_upwards [hρ.mono] with ω hρm
      intro k m hkm
      refine ENNReal.pow_le_pow_left ?_
      refine iSup_le fun t ↦ ?_
      have hρkm : ρ k ω ≤ ρ m ω := hρm hkm
      have hu_le : ((min (t : WithTop ℝ≥0) (ρ k ω)).untopA : WithTop ℝ≥0) ≤ ρ m ω := by
        rw [coe_untopA_min]
        exact (min_le_right _ _).trans hρkm
      have hstop_eq : stoppedProcess D (ρ k) t ω =
          stoppedProcess D (ρ m) ((min (t : WithTop ℝ≥0) (ρ k ω)).untopA) ω := by
        have hmin : min ((min (t : WithTop ℝ≥0) (ρ k ω)).untopA : WithTop ℝ≥0) (ρ m ω) =
            ((min (t : WithTop ℝ≥0) (ρ k ω)).untopA : WithTop ℝ≥0) := min_eq_left hu_le
        simp only [stoppedProcess, hmin, WithTop.untopA_coe_nnreal]
      calc ‖stoppedProcess D (ρ k) t ω‖ₑ
          = ‖stoppedProcess D (ρ m) ((min (t : WithTop ℝ≥0) (ρ k ω)).untopA) ω‖ₑ := by rw [hstop_eq]
        _ ≤ totalSup (stoppedProcess D (ρ m)) ω := by
            simp only [totalSup, stoppedProcess]
            exact le_iSup (fun s : ℝ≥0 ↦ ‖D (min (s : WithTop ℝ≥0) (ρ m ω)).untopA ω‖ₑ) _
    have hmeas (k : ℕ) : AEMeasurable (fun ω ↦ (totalSup (stoppedProcess D (ρ k)) ω) ^ 2) P := by
      have hMeasT : AEMeasurable (fun ω ↦ totalSup (stoppedProcess D (ρ k)) ω) P := by
        have hrat : (fun ω ↦ totalSup (stoppedProcess D (ρ k)) ω) =ᵐ[P]
            fun ω ↦ ⨆ q : ℚ≥0, ‖stoppedProcess D (ρ k) (q : ℝ≥0) ω‖ₑ := by
          filter_upwards [hρ_rightContinuous k] with ω hrc
          exact totalSup_eq_iSup_rat (stoppedProcess D (ρ k)) ω hrc
        refine (aemeasurable_congr hrat).2 ?_
        exact (Measurable.iSup fun q : ℚ≥0 ↦
          (((hD_stopped_mart k).stronglyMeasurable (q : ℝ≥0)).measurable.mono (𝓕.le _) le_rfl).enorm).aemeasurable
      exact hMeasT.pow_const 2
    have hsup_eq : (fun ω ↦ (totalSup D ω) ^ 2) =ᵐ[P]
        fun ω ↦ ⨆ k : ℕ, (totalSup (stoppedProcess D (ρ k)) ω) ^ 2 := by
      filter_upwards [hρ.mono, hρ.tendsto_top, hDcad] with ω hρm hρtop hDcadω
      have hsup_eq_ω : (⨆ k : ℕ, totalSup (stoppedProcess D (ρ k)) ω) = totalSup D ω := by
        apply le_antisymm
        · refine iSup_le fun k ↦ ?_
          refine iSup_le fun t ↦ ?_
          simp only [totalSup, stoppedProcess]
          exact le_iSup (fun s : ℝ≥0 ↦ ‖D s ω‖ₑ) _
        · refine iSup_le fun t ↦ ?_
          have hlt : (t : WithTop ℝ≥0) < ⊤ := WithTop.coe_lt_top t
          obtain ⟨k, hk⟩ := (hρtop.eventually (Ioi_mem_nhds hlt)).exists
          have hstop : stoppedProcess D (ρ k) t ω = D t ω :=
            stoppedProcess_eq_of_le (le_of_lt hk)
          calc ‖D t ω‖ₑ = ‖stoppedProcess D (ρ k) t ω‖ₑ := by rw [hstop]
            _ ≤ totalSup (stoppedProcess D (ρ k)) ω := by
                simp only [totalSup]
                exact le_iSup (fun s : ℝ≥0 ↦ ‖stoppedProcess D (ρ k) s ω‖ₑ) t
            _ ≤ ⨆ m : ℕ, totalSup (stoppedProcess D (ρ m)) ω :=
                le_iSup (fun m : ℕ ↦ totalSup (stoppedProcess D (ρ m)) ω) k
      rw [← hsup_eq_ω, ENNReal.iSup_pow]
    calc ∫⁻ ω, (totalSup D ω) ^ 2 ∂P
        = ∫⁻ ω, (⨆ k : ℕ, (totalSup (stoppedProcess D (ρ k)) ω) ^ 2) ∂P :=
            lintegral_congr_ae hsup_eq
      _ = ⨆ k : ℕ, ∫⁻ ω, (totalSup (stoppedProcess D (ρ k)) ω) ^ 2 ∂P :=
            lintegral_iSup' hmeas hmono_ae
      _ ≤ 4 * ∫⁻ ω, TQ ω ∂P := iSup_le hDoob_k
  -- Finiteness of the terminal variation and of `totalSup D`.
  have hsup_fin : ∫⁻ ω, (totalSup D ω) ^ 2 ∂P < ∞ :=
    lt_of_le_of_lt hsup_bound (ENNReal.mul_lt_top (by norm_num) hQint)
  have hTS_fin : ∫⁻ ω, totalSup D ω ∂P < ∞ := by
    have hle : ∫⁻ ω, totalSup D ω ∂P ≤ ∫⁻ ω, (1 + (totalSup D ω) ^ 2) ∂P := by
      refine lintegral_mono fun ω ↦ ?_
      by_cases h : totalSup D ω = ⊤
      · simp [h]
      · have hfin : totalSup D ω < ⊤ := lt_top_iff_ne_top.2 h
        have hx : (totalSup D ω).toReal ≤ 1 + ((totalSup D ω).toReal) ^ 2 := by
          rcases lt_or_ge 1 (totalSup D ω).toReal with h1 | h1
          · nlinarith [sq_nonneg (totalSup D ω).toReal]
          · nlinarith [sq_nonneg (totalSup D ω).toReal]
        calc totalSup D ω = ENNReal.ofReal (totalSup D ω).toReal := (ENNReal.ofReal_toReal hfin.ne).symm
          _ ≤ ENNReal.ofReal (1 + ((totalSup D ω).toReal) ^ 2) := ENNReal.ofReal_le_ofReal hx
          _ = 1 + (totalSup D ω) ^ 2 := by
              rw [ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_one,
                ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_toReal hfin.ne]
    refine lt_of_le_of_lt hle ?_
    rw [lintegral_add_left' measurable_const.aemeasurable]
    rw [lintegral_const, measure_univ, mul_one]
    exact ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, hsup_fin⟩
  -- Build an integrable dominating function for `D`.
  let SQ : Ω → ℝ≥0∞ := fun ω ↦ ⨆ q : ℚ≥0, ‖D (q : ℝ≥0) ω‖ₑ
  have hSQ_meas : Measurable SQ := by
    refine Measurable.iSup fun q : ℚ≥0 ↦ ?_
    exact ((hD.stronglyAdapted (q : ℝ≥0)).mono (𝓕.le _)).measurable.enorm
  have hSQ_eq : SQ =ᵐ[P] totalSup D := by
    filter_upwards [hDcad] with ω hω
    exact (totalSup_eq_iSup_rat D ω hω.isRightContinuous).symm
  have hSQ_int : ∫⁻ ω, SQ ω ∂P < ∞ := by
    rw [lintegral_congr_ae hSQ_eq]
    exact hTS_fin
  have hSQ_lt_top : ∀ᵐ ω ∂P, SQ ω < ⊤ := ae_lt_top hSQ_meas hSQ_int.ne
  let G : Ω → ℝ := fun ω ↦ (SQ ω).toReal
  have hG_int : Integrable G P := by
    refine ⟨(hSQ_meas.ennreal_toReal).aestronglyMeasurable, ?_⟩
    refine lt_of_le_of_lt (lintegral_mono fun ω ↦ ?_) hSQ_int
    rw [show ‖G ω‖ₑ = ENNReal.ofReal (SQ ω).toReal by
      simp only [G, Real.enorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg]]
    exact ENNReal.ofReal_toReal_le
  have hG_bound : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ‖D t ω‖ ≤ G ω := by
    filter_upwards [hDcad, hSQ_eq, hSQ_lt_top] with ω hcadω hSQω hSQfin t
    have h1 : ‖D t ω‖ₑ ≤ SQ ω := by
      rw [hSQω]
      simp only [totalSup]
      exact le_iSup (fun s : ℝ≥0 ↦ ‖D s ω‖ₑ) t
    have h2 : ‖D t ω‖ₑ ≠ ⊤ := ne_top_of_le_ne_top (ne_of_lt hSQfin) h1
    have h3 : ‖D t ω‖ = (‖D t ω‖ₑ).toReal := by
      rw [Real.enorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _), Real.norm_eq_abs]
    rw [h3]
    exact (ENNReal.toReal_le_toReal h2 (ne_of_lt hSQfin)).2 h1
  have hD_mart : Martingale D 𝓕 P :=
    martingale_of_isLocalMartingale_of_ae_norm_le h𝓕 hD
      (hDcad.mono fun ω h ↦ h.isRightContinuous) hG_int hG_bound
  have hD_bounded : ⨆ t, eLpNorm (D t) 2 P < ∞ := by
    have hTS_eLp : eLpNorm (totalSup D) 2 P < ∞ := by
      have hmeasTS : AEMeasurable (fun ω ↦ totalSup D ω) P :=
        (aemeasurable_congr hSQ_eq.symm).2 hSQ_meas.aemeasurable
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (p := (2 : ℝ≥0∞)) (μ := P)
        (f := fun ω ↦ totalSup D ω) (by norm_num) (by norm_num) hmeasTS.aestronglyMeasurable]
      rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num]
      have hpow : ∫⁻ ω, ‖totalSup D ω‖ₑ ^ (2 : ℝ) ∂P = ∫⁻ ω, (totalSup D ω) ^ 2 ∂P := by
        refine lintegral_congr fun ω ↦ ?_
        rw [show ‖totalSup D ω‖ₑ = totalSup D ω by simp, ENNReal.rpow_two]
      rw [hpow]
      exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hsup_fin.ne
    refine lt_of_le_of_lt (iSup_le fun t ↦ ?_) hTS_eLp
    refine eLpNorm_mono_enorm_ae ?_ ?_
    · exact (((hD.stronglyAdapted t).measurable.mono (𝓕.le t) le_rfl)).aestronglyMeasurable
    · filter_upwards [] with ω
      simp only [totalSup]
      exact le_iSup (fun s : ℝ≥0 ↦ ‖D s ω‖ₑ) t
  exact ⟨⟨hD_mart, hDcad, hD_bounded⟩, hsup_bound⟩

end PublicLemmaTwo

end Kallenberg.Internal.Semimartingales
