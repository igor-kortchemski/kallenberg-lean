/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Feller.GoodPath
public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Semimartingales.DefinitionsDecomposition
public import Kallenberg.Internal.Semimartingales.OptionalCovariationExistence
public import Kallenberg.Internal.Semimartingales.CovariationJumps
public import Kallenberg.Internal.Semimartingales.IntegralChainRule
public import Kallenberg.Internal.Semimartingales.SemimartingaleIntegralExistence
public import Kallenberg.Internal.Semimartingales.IntegralBilinearity
public import Kallenberg.Internal.Semimartingales.JumpPathDecomposition
public import Kallenberg.Internal.Semimartingales.LocalMartingaleIntegralClosure
public import Kallenberg.Internal.Semimartingales.PureJumpSemimartingaleProperties
public import Kallenberg.Internal.Semimartingales.PureJumpBrackets
public import Kallenberg.Internal.Semimartingales.PureJumpCharacterization
public import Kallenberg.Internal.Semimartingales.ContinuousMartingalePart
public import Kallenberg.Internal.StochasticCalculus.QuadraticVariationLinearity
public import Kallenberg.Internal.Semimartingales.PathJumps

/-! # Decomposition of the covariation of two semi-martingales

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.MartingaleParts`. The
continuous martingale part is linear, so the identity `[X^c, Y^c] = [X, Y]^c` follows by
polarization from the case `X = Y`. The decomposition of `[X, Y]` is then read on its jumps. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

/-! ### Paths -/

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- The continuous part of a process of locally finite variation is linear:
`(a A + b B)^c = a A^c + b B^c`. -/
theorem finiteVariationContinuousPart_linear {A B : ℝ≥0 → Ω → ℝ} (hAc : ∀ᵐ ω ∂P, IsCadlag fun t ↦ A t ω)
    (hAv : HasLocallyFiniteVariation P A) (hBc : ∀ᵐ ω ∂P, IsCadlag fun t ↦ B t ω) (hBv : HasLocallyFiniteVariation P B) (a b : ℝ) :
    Indistinguishable P (finiteVariationContinuousPart fun t ω ↦ a * A t ω + b * B t ω)
      fun t ω ↦ a * finiteVariationContinuousPart A t ω + b * finiteVariationContinuousPart B t ω := by
  filter_upwards [hAc, hAv, hBc, hBv] with ω h1 h2 h3 h4 t
  have h5 := (summable_abs_pathJump h2 h1.isRightContinuous t).of_abs
  have h6 := (summable_abs_pathJump h4 h3.isRightContinuous t).of_abs
  simp only [finiteVariationContinuousPart]
  rw [tsum_congr fun s : Set.Iic t ↦ pathJump_linear h1 h3 a b (s : ℝ≥0), (h5.mul_left a).tsum_add (h6.mul_left b), tsum_mul_left,
    tsum_mul_left]
  ring

variable [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-! ### The covariation of the continuous martingale parts -/

/-- Used for [kallenberg2021], Theorem 20.14 (i): the continuous martingale part is linear,
`(a X + b Y)^c = a X^c + b Y^c`. -/
theorem isContinuousMartingalePart_linear (h𝓕 : 𝓕.IsCompleteFor P) {X Y Xc Yc : ℝ≥0 → Ω → ℝ}
    (hXc : IsContinuousMartingalePart 𝓕 P X Xc) (hYc : IsContinuousMartingalePart 𝓕 P Y Yc) (a b : ℝ) :
    IsContinuousMartingalePart 𝓕 P (fun t ω ↦ a * X t ω + b * Y t ω) fun t ω ↦ a * Xc t ω + b * Yc t ω where
  isSemimartingale := (isSemimartingale_of_isLocalMartingale_and_linear h𝓕).2.2 X Y hXc.isSemimartingale hYc.isSemimartingale a b
  isContinuousLocalMartingale := IsContinuousLocalMartingale.add h𝓕
    (IsContinuousLocalMartingale.const_mul hXc.isContinuousLocalMartingale a)
    (IsContinuousLocalMartingale.const_mul hYc.isContinuousLocalMartingale b)
  zero := by
    filter_upwards [hXc.zero, hYc.zero] with ω h1 h2
    rw [h1, h2, mul_zero, mul_zero, add_zero]
  isPurelyDiscontinuous := IsPurelyDiscontinuousSemimartingale.congr h𝓕
    (isPurelyDiscontinuousSemimartingale_linear h𝓕 hXc.isPurelyDiscontinuous hYc.isPurelyDiscontinuous a b)
    (.of_forall fun ω t ↦ by ring)

/-- [kallenberg2021], Corollary 20.15, last sentence, second part: `[X^c, Y^c] = [X, Y]^c`. The
right-hand side is the continuous part of the process `C = [X, Y]` of locally finite variation. -/
theorem isOptionalCovariation_of_isContinuousMartingalePart (h𝓕 : 𝓕.IsCompleteFor P) {X Y Xc Yc C : ℝ≥0 → Ω → ℝ}
    (hXc : IsContinuousMartingalePart 𝓕 P X Xc) (hYc : IsContinuousMartingalePart 𝓕 P Y Yc)
    (hC : IsOptionalCovariation 𝓕 P X Y C) : IsOptionalCovariation 𝓕 P Xc Yc (finiteVariationContinuousPart C) := by
  have hadd (U V : ℝ≥0 → Ω → ℝ) : (fun t ω ↦ 1 * U t ω + 1 * V t ω) = fun t ω ↦ U t ω + V t ω :=
    funext fun t ↦ funext fun ω ↦ by ring
  have hsub (U V : ℝ≥0 → Ω → ℝ) : (fun t ω ↦ 1 * U t ω + -1 * V t ω) = fun t ω ↦ U t ω - V t ω :=
    funext fun t ↦ funext fun ω ↦ by ring
  have h1 := isContinuousMartingalePart_linear h𝓕 hXc hYc 1 1
  have h2 := isContinuousMartingalePart_linear h𝓕 hXc hYc 1 (-1)
  rw [hadd, hadd] at h1
  rw [hsub, hsub] at h2
  have hS := exists_isOptionalCovariation_and_unique h𝓕 h1.isSemimartingale h1.isSemimartingale
  have hD := exists_isOptionalCovariation_and_unique h𝓕 h2.isSemimartingale h2.isSemimartingale
  obtain ⟨S, hS'⟩ := hS.1
  obtain ⟨D, hD'⟩ := hD.1
  obtain ⟨-, hSc, -, hSv⟩ := hS.2.2 S hS'
  obtain ⟨-, hDc, -, hDv⟩ := hD.2.2 D hD'
  have h3 := (isOptionalCovariation_finiteVariationContinuousPart_and_jumpPart h𝓕 h1 hS').1
  have h4 := (isOptionalCovariation_finiteVariationContinuousPart_and_jumpPart h𝓕 h2 hD').1
  have hXcs := (isSemimartingale_of_isLocalMartingale_and_linear h𝓕).1 Xc hXc.isContinuousLocalMartingale.toIsLocalMartingale
    (hXc.isContinuousLocalMartingale.continuous.mono fun ω h ↦ h.isCadlag)
  have hYcs := (isSemimartingale_of_isLocalMartingale_and_linear h𝓕).1 Yc hYc.isContinuousLocalMartingale.toIsLocalMartingale
    (hYc.isContinuousLocalMartingale.continuous.mono fun ω h ↦ h.isCadlag)
  have h5 : Indistinguishable P C fun t ω ↦ 1 / 4 * S t ω + -(1 / 4) * D t ω :=
    ((exists_isOptionalCovariation_and_unique h𝓕 hXc.isSemimartingale hYc.isSemimartingale).2.1 _ _ hC
      (isOptionalCovariation_polarization h𝓕 hXc.isSemimartingale hYc.isSemimartingale hS' hD')).trans
        (.of_forall fun ω t ↦ by ring)
  have h6 := (indistinguishable_finiteVariationJumpPart_and_continuousPart h5).2.trans
    (finiteVariationContinuousPart_linear hSc hSv hDc hDv (1 / 4) (-(1 / 4)))
  refine IsOptionalCovariation.congr h𝓕 (isOptionalCovariation_polarization h𝓕 hXcs hYcs h3 h4) (.refl P Xc) (.refl P Yc) ?_
  filter_upwards [h6] with ω h t
  rw [h t]
  ring

/-- [kallenberg2021], Corollary 20.15 (ii): almost surely, for all `t`,
`[X, Y]_t = [X^c, Y^c]_t + ∑_{s ≤ t} ΔX_s ΔY_s`, and the sum converges absolutely. Here `C = [X, Y]`
and `D = [X^c, Y^c]`. -/
theorem ae_optionalCovariation_eq_add_tsum (h𝓕 : 𝓕.IsCompleteFor P) {X Y Xc Yc C D : ℝ≥0 → Ω → ℝ}
    (hXc : IsContinuousMartingalePart 𝓕 P X Xc) (hYc : IsContinuousMartingalePart 𝓕 P Y Yc)
    (hC : IsOptionalCovariation 𝓕 P X Y C) (hD : IsOptionalCovariation 𝓕 P Xc Yc D) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (Summable fun s : Set.Iic t ↦ |pathJump (fun r ↦ X r ω) (s : ℝ≥0) * pathJump (fun r ↦ Y r ω) (s : ℝ≥0)|) ∧
        C t ω = D t ω + ∑' s : Set.Iic t, pathJump (fun r ↦ X r ω) (s : ℝ≥0) * pathJump (fun r ↦ Y r ω) (s : ℝ≥0) := by
  obtain ⟨hXcs, hYcs⟩ := isSemimartingale_of_isOptionalCovariation hD
  have h1 := (exists_isOptionalCovariation_and_unique h𝓕 hXcs hYcs).2.1 _ _ hD
    (isOptionalCovariation_of_isContinuousMartingalePart h𝓕 hXc hYc hC)
  obtain ⟨-, hCc, -, hCv⟩ := (exists_isOptionalCovariation_and_unique h𝓕 hXc.isSemimartingale hYc.isSemimartingale).2.2 C hC
  filter_upwards [h1, hCc, hCv, ae_pathJump_optionalCovariation h𝓕 hC] with ω h2 h3 h4 h5 t
  refine ⟨(summable_abs_pathJump h4 h3.isRightContinuous t).congr fun s ↦ by rw [h5 (s : ℝ≥0)], ?_⟩
  rw [h2 t, finiteVariationContinuousPart, tsum_congr fun s : Set.Iic t ↦ h5 (s : ℝ≥0), sub_add_cancel]

/-! ### The continuous martingale part of an integral -/

/-- Step for [kallenberg2021], Corollary 20.15, last sentence: if `N` is a continuous local
martingale and `V` is locally bounded and predictable, then `V · N` is a continuous local
martingale. -/
theorem isContinuousLocalMartingale_predictableIntegral (h𝓕 : 𝓕.IsCompleteFor P) {N V I : ℝ≥0 → Ω → ℝ}
    (hN : IsContinuousLocalMartingale 𝓕 P N) (hI : IsPredictableIntegral 𝓕 P N V I) : IsContinuousLocalMartingale 𝓕 P I := by
  refine ⟨isLocalMartingale_predictableIntegral h𝓕 hN.toIsLocalMartingale hI, ?_⟩
  have hNs := (isSemimartingale_of_isLocalMartingale_and_linear h𝓕).1 N hN.toIsLocalMartingale
    (hN.continuous.mono fun ω h ↦ h.isCadlag)
  obtain ⟨M, A, hdec⟩ := ((exists_isPredictableIntegral_and_unique h𝓕 hNs hI.1).2.2 I hI).1
  filter_upwards [hN.continuous, ae_pathJump_predictableIntegral h𝓕 hI, hdec.isCadlag_martingale, hdec.isCadlag_variation,
    hdec.indistinguishable] with ω h1 h2 h3 h4 h5
  have h6 : IsCadlag fun t ↦ I t ω := by
    rw [show (fun t ↦ I t ω) = fun t ↦ M t ω + A t ω from funext h5]
    exact h3.fun_add h4
  refine continuous_of_isCadlag_of_pathJump_eq_zero h6 fun t ↦ ?_
  rw [h2 t, Kallenberg.Internal.Feller.pathJump_eq_zero_of_continuousAt h1.continuousAt, mul_zero]

/-- [kallenberg2021], Corollary 20.15, last sentence, first part: `(V · X)^c = V · X^c` for a
semi-martingale `X` and `V` locally bounded and predictable. Here `Y = V · X`, and the two sides
have the same versions. -/
theorem isContinuousMartingalePart_predictableIntegral_iff (h𝓕 : 𝓕.IsCompleteFor P) {X Xc V Y : ℝ≥0 → Ω → ℝ}
    (hXc : IsContinuousMartingalePart 𝓕 P X Xc) (hY : IsPredictableIntegral 𝓕 P X V Y) (I : ℝ≥0 → Ω → ℝ) :
    IsContinuousMartingalePart 𝓕 P Y I ↔ IsPredictableIntegral 𝓕 P Xc V I := by
  have hXcl := hXc.isContinuousLocalMartingale
  have hXcs := (isSemimartingale_of_isLocalMartingale_and_linear h𝓕).1 Xc hXcl.toIsLocalMartingale
    (hXcl.continuous.mono fun ω h ↦ h.isCadlag)
  have hYs := ((exists_isPredictableIntegral_and_unique h𝓕 hXc.isSemimartingale hY.1).2.2 Y hY).1
  obtain ⟨⟨I₀, hI₀⟩, -, hreg⟩ := exists_isPredictableIntegral_and_unique h𝓕 hXcs hY.1
  have hXd := (isContinuousMartingalePart_iff_isPurelyDiscontinuousSemimartingale_sub h𝓕 hXc.isSemimartingale hXcl hXc.zero).1 hXc
  have key {J : ℝ≥0 → Ω → ℝ} (hJ : IsPredictableIntegral 𝓕 P Xc V J) : IsContinuousMartingalePart 𝓕 P Y J := by
    refine (isContinuousMartingalePart_iff_isPurelyDiscontinuousSemimartingale_sub h𝓕 hYs
      (isContinuousLocalMartingale_predictableIntegral h𝓕 hXcl hJ) (hreg J hJ).2).2 ?_
    -- `Y - J` is the integral `V · (X - X^c)`
    exact isPurelyDiscontinuousSemimartingale_of_isPredictableIntegral h𝓕 hXd
      (IsPredictableIntegral.congr_indistinguishable h𝓕 (isPredictableIntegral_linear h𝓕 hY hY hJ 1 (-1)).2
        (.of_forall fun ω t ↦ by ring) (.refl P V) (.of_forall fun ω t ↦ by ring))
  refine ⟨fun h ↦ ?_, key⟩
  exact IsPredictableIntegral.congr_indistinguishable h𝓕 hI₀ (.refl P Xc) (.refl P V)
    ((exists_isContinuousMartingalePart_and_unique h𝓕 hYs).2.1 _ _ (key hI₀) h)

end Kallenberg.Internal.Semimartingales
