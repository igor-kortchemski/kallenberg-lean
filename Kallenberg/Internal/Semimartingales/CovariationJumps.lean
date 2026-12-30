/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Internal.Semimartingales.OptionalCovariationExistence
public import Kallenberg.Internal.Semimartingales.IntegralChainRule
public import Kallenberg.Internal.Semimartingales.PathJumpSum
public import Kallenberg.Internal.Semimartingales.SemimartingalePaths

/-! # Jumps of [X, Y], sum of the squares of the jumps, weighted sums of increments

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.OptionalCovariation`. The
jumps of `[X, Y]` come from the integration by parts formula and the jumps of the integral. The
weighted sums of products of increments are combinations of left-endpoint sums. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

/-! ### Paths -/

section Paths

/-- The left limit of a product of regular paths is the product of the left limits. -/
private lemma leftLim_mul_of_isCadlag {x y : ℝ≥0 → ℝ} (hx : IsCadlag x) (hy : IsCadlag y) (t : ℝ≥0) :
    Function.leftLim (fun s ↦ x s * y s) t = Function.leftLim x t * Function.leftLim y t := by
  by_cases h : 𝓝[<] t = ⊥
  · rw [leftLim_eq_of_eq_bot _ h, leftLim_eq_of_eq_bot _ h, leftLim_eq_of_eq_bot _ h]
  · exact leftLim_eq_of_tendsto (h := neBot_iff.2 h) ((hx.tendsto_nhdsLT_leftLim t).mul (hy.tendsto_nhdsLT_leftLim t))

/-- The jump of `x y - c - i - j`, for regular paths. -/
private lemma pathJump_mul_sub_sub {x y i j : ℝ≥0 → ℝ} (hx : IsCadlag x) (hy : IsCadlag y) (hi : IsCadlag i) (hj : IsCadlag j) (c : ℝ)
    (t : ℝ≥0) : pathJump (fun s ↦ x s * y s - c - i s - j s) t =
      x t * y t - Function.leftLim x t * Function.leftLim y t - pathJump i t - pathJump j t := by
  have h1 : Function.leftLim (fun s ↦ x s * y s - c - i s - j s) t =
      Function.leftLim x t * Function.leftLim y t - c - Function.leftLim i t - Function.leftLim j t := by
    by_cases h : 𝓝[<] t = ⊥
    · simp only [leftLim_eq_of_eq_bot _ h]
    · exact leftLim_eq_of_tendsto (h := neBot_iff.2 h) (((((hx.tendsto_nhdsLT_leftLim t).mul (hy.tendsto_nhdsLT_leftLim t)).sub_const c).sub
        (hi.tendsto_nhdsLT_leftLim t)).sub (hj.tendsto_nhdsLT_leftLim t))
  rw [pathJump, h1, pathJump, pathJump]
  ring

end Paths

/-! ### Preliminaries on semi-martingales -/

section Preliminaries

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- The product of two processes with almost surely regular paths has almost surely regular paths.
-/
private lemma ae_isCadlag_mul {X Y : ℝ≥0 → Ω → ℝ} (hX : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω) (hY : ∀ᵐ ω ∂P, IsCadlag fun t ↦ Y t ω) :
    ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω * Y t ω := by
  filter_upwards [hX, hY] with ω h1 h2
  exact h1.mul h2

end Preliminaries

/-! ### Jumps of the covariation -/

section Jumps

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- [kallenberg2021], Theorem 20.6 (iv): `Δ[X, Y] = ΔX ΔY`, almost surely at all times together. For
`Y = X` this is `Δ[X] = (ΔX)²`. -/
theorem ae_pathJump_optionalCovariation (h𝓕 : 𝓕.IsCompleteFor P) {X Y C : ℝ≥0 → Ω → ℝ}
    (hC : IsOptionalCovariation 𝓕 P X Y C) :
    ∀ᵐ ω ∂P, ∀ t, pathJump (fun s ↦ C s ω) t = pathJump (fun s ↦ X s ω) t * pathJump (fun s ↦ Y s ω) t := by
  obtain ⟨hX, hY⟩ := isSemimartingale_of_isOptionalCovariation hC
  obtain ⟨I, J, hI, hJ, hCIJ⟩ := hC
  have hIs := ((exists_isPredictableIntegral_and_unique h𝓕 hY hI.1).2.2 I hI).1
  have hJs := ((exists_isPredictableIntegral_and_unique h𝓕 hX hJ.1).2.2 J hJ).1
  filter_upwards [hCIJ, ae_isCadlag_of_isSemimartingale hX, ae_isCadlag_of_isSemimartingale hY, ae_isCadlag_of_isSemimartingale hIs,
    ae_isCadlag_of_isSemimartingale hJs, ae_pathJump_predictableIntegral h𝓕 hI, ae_pathJump_predictableIntegral h𝓕 hJ]
    with ω h1 h2 h3 h4 h5 h6 h7 t
  rw [show (fun s ↦ C s ω) = fun s ↦ X s ω * Y s ω - X 0 ω * Y 0 ω - I s ω - J s ω from funext h1,
    pathJump_mul_sub_sub h2 h3 h4 h5, h6 t, h7 t]
  simp only [pathJump, leftLimProcess]
  ring

/-- [kallenberg2021], after Theorem 20.8: almost surely, for all `t`, `∑_{s ≤ t} (ΔX_s)² ≤ [X]_t`,
and the sum converges. -/
theorem ae_tsum_sq_pathJump_le (h𝓕 : 𝓕.IsCompleteFor P) {X Q : ℝ≥0 → Ω → ℝ} (hQ : IsOptionalCovariation 𝓕 P X X Q) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (Summable fun s : Set.Iic t ↦ pathJump (fun r ↦ X r ω) (s : ℝ≥0) ^ 2) ∧
      ∑' s : Set.Iic t, pathJump (fun r ↦ X r ω) (s : ℝ≥0) ^ 2 ≤ Q t ω := by
  have hX := (isSemimartingale_of_isOptionalCovariation hQ).1
  obtain ⟨-, hcad, hzero, -⟩ := (exists_isOptionalCovariation_and_unique h𝓕 hX hX).2.2 Q hQ
  filter_upwards [ae_pathJump_optionalCovariation h𝓕 hQ, ae_monotone_of_isOptionalCovariation_self h𝓕 hQ, hcad, hzero] with ω h1 h2 h3 h4 t
  have h5 (s : ℝ≥0) : pathJump (fun r ↦ X r ω) s ^ 2 = pathJump (fun r ↦ Q r ω) s := by rw [h1 s, sq]
  refine ⟨by simpa only [h5] using summable_pathJump_of_monotone h2 h3.isRightContinuous t, ?_⟩
  have h6 : Q 0 ω - pathJumpSum (fun r ↦ Q r ω) 0 ≤ Q t ω - pathJumpSum (fun r ↦ Q r ω) t :=
    monotone_sub_pathJumpSum h2 h3.isRightContinuous zero_le
  rw [h4, pathJumpSum_zero, sub_zero, sub_nonneg] at h6
  simpa only [h5, pathJumpSum] using h6

end Jumps

/-! ### Weighted sums of products of increments -/

section WeightedSums

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- For `I = X_- · Y` and `H` adapted and regular, the integral `H_- · I` exists and is
`(H X)_- · Y`. -/
private lemma exists_isPredictableIntegral_leftLimProcess_mul (h𝓕 : 𝓕.IsCompleteFor P) {X Y H I : ℝ≥0 → Ω → ℝ} (hX : IsSemimartingale 𝓕 P X)
    (hY : IsSemimartingale 𝓕 P Y) (hH : Adapted 𝓕 H) (hHc : ∀ᵐ ω ∂P, IsCadlag fun t ↦ H t ω)
    (hI : IsPredictableIntegral 𝓕 P Y (leftLimProcess X) I) :
    ∃ Z : ℝ≥0 → Ω → ℝ, IsPredictableIntegral 𝓕 P I (leftLimProcess H) Z ∧
      IsPredictableIntegral 𝓕 P Y (leftLimProcess fun t ω ↦ H t ω * X t ω) Z := by
  have hK := isLocallyBoundedPredictable_leftLimProcess h𝓕 hH hHc
  have hIs := ((exists_isPredictableIntegral_and_unique h𝓕 hY hI.1).2.2 I hI).1
  obtain ⟨Z, hZ⟩ := (exists_isPredictableIntegral_and_unique h𝓕 hIs hK).1
  have hXc := ae_isCadlag_of_isSemimartingale hX
  refine ⟨Z, hZ, IsPredictableIntegral.congr h𝓕 ((isPredictableIntegral_chain_rule h𝓕 hK hI Z).1 hZ) (.refl P Y)
    (isLocallyBoundedPredictable_leftLimProcess h𝓕 (fun t ↦ (hH t).mul (adapted_of_isSemimartingale hX t))
      (ae_isCadlag_mul hHc hXc)).isPredictableProcess ?_ (.refl P Z)⟩
  filter_upwards [hHc, hXc] with ω h1 h2 t _
  exact (leftLim_mul_of_isCadlag h1 h2 t).symm

/-- Step for [kallenberg2021], Theorem 20.7, the weighted form of the limit in Theorem 20.6 (ii):
let `H` be adapted, with almost surely regular paths, and `C = [X, Y]`. For partitions
`0 = s n 0 ≤ s n 1 ≤ ⋯ ≤ s n (κ n) = t` of `[0, t]` with mesh tending to `0`, the sums of the
products of the increments of `X` and `Y`, weighted by the values of `H` at the left endpoints, tend
in probability to the Stieltjes integral of `H_-` with respect to `C` on `(0, t]`. -/
theorem tendstoInMeasure_sum_mul_increments_of_isOptionalCovariation (h𝓕 : 𝓕.IsCompleteFor P) {X Y C H : ℝ≥0 → Ω → ℝ}
    (hH : Adapted 𝓕 H) (hHc : ∀ᵐ ω ∂P, IsCadlag fun t ↦ H t ω) (hC : IsOptionalCovariation 𝓕 P X Y C) {t : ℝ≥0} {κ : ℕ → ℕ}
    {s : ℕ → ℕ → ℝ≥0} (hs0 : ∀ n, s n 0 = 0) (hst : ∀ n, s n (κ n) = t) (hmono : ∀ n, ∀ k < κ n, s n k ≤ s n (k + 1))
    (hmesh : Tendsto (fun n ↦ (Finset.range (κ n)).sup fun k ↦ s n (k + 1) - s n k) atTop (𝓝 0)) :
    TendstoInMeasure P (fun n ω ↦ ∑ k ∈ Finset.range (κ n),
      H (s n k) ω * (X (s n (k + 1)) ω - X (s n k) ω) * (Y (s n (k + 1)) ω - Y (s n k) ω)) atTop
        (finiteVariationIntegral (leftLimProcess H) C t) := by
  obtain ⟨hX, hY⟩ := isSemimartingale_of_isOptionalCovariation hC
  obtain ⟨hCa, hCc, -, hCv⟩ := (exists_isOptionalCovariation_and_unique h𝓕 hX hY).2.2 C hC
  obtain ⟨I, J, hI, hJ, hCIJ⟩ := hC
  have hK := isLocallyBoundedPredictable_leftLimProcess h𝓕 hH hHc
  obtain ⟨U, hU, hU'⟩ := exists_isPredictableIntegral_leftLimProcess_mul h𝓕 hX hY hH hHc hI
  obtain ⟨V, hV, hV'⟩ := exists_isPredictableIntegral_leftLimProcess_mul h𝓕 hY hX hH hHc hJ
  have hW : IsPredictableIntegral 𝓕 P C (leftLimProcess H) (finiteVariationIntegral (leftLimProcess H) C) :=
    ((isPredictableIntegral_iff_isL2MartingaleIntegral_and_iff_indistinguishable h𝓕 hK).2 C _ hCa hCc hCv).2 (.refl P _)
  -- `I + J + C` is `X Y - X_0 Y_0`, and has the increments of `X Y`
  have hUV := (isPredictableIntegral_linear h𝓕 hU hU hV 1 1).2
  have hS := (isPredictableIntegral_linear h𝓕 hUV hUV hW 1 1).2
  have h1 := tendstoInMeasure_riemannSum_predictableIntegral h𝓕 hH hHc hS hs0 hst hmono hmesh
  have h2 := tendstoInMeasure_riemannSum_predictableIntegral h𝓕 (H := fun t ω ↦ H t ω * X t ω) (fun t ↦ (hH t).mul (adapted_of_isSemimartingale hX t))
    (ae_isCadlag_mul hHc (ae_isCadlag_of_isSemimartingale hX)) hU' hs0 hst hmono hmesh
  have h3 := tendstoInMeasure_riemannSum_predictableIntegral h𝓕 (H := fun t ω ↦ H t ω * Y t ω) (fun t ↦ (hH t).mul (adapted_of_isSemimartingale hY t))
    (ae_isCadlag_mul hHc (ae_isCadlag_of_isSemimartingale hY)) hV' hs0 hst hmono hmesh
  have hsub {Z : ℕ → Ω → ℝ} {g : Ω → ℝ} (h : TendstoInMeasure P Z atTop g) :
      TendstoInMeasure P (fun n ω ↦ Z n ω - g ω) atTop (fun _ ↦ 0) := fun ε hε ↦ by
    simpa only [sub_zero, edist_eq_enorm_sub] using h ε hε
  refine tendstoInMeasure_of_sub_zero ((tendstoInMeasure_zero_sub_real (tendstoInMeasure_zero_sub_real (hsub h1) (hsub h2))
    (hsub h3)).congr_left fun n ↦ ?_)
  filter_upwards [hCIJ] with ω hω
  have h4 : ∑ k ∈ Finset.range (κ n), H (s n k) ω * (X (s n (k + 1)) ω - X (s n k) ω) * (Y (s n (k + 1)) ω - Y (s n k) ω) =
      ∑ k ∈ Finset.range (κ n), H (s n k) ω * ((1 * (1 * I (s n (k + 1)) ω + 1 * J (s n (k + 1)) ω) + 1 * C (s n (k + 1)) ω) -
        (1 * (1 * I (s n k) ω + 1 * J (s n k) ω) + 1 * C (s n k) ω)) -
      ∑ k ∈ Finset.range (κ n), H (s n k) ω * X (s n k) ω * (Y (s n (k + 1)) ω - Y (s n k) ω) -
        ∑ k ∈ Finset.range (κ n), H (s n k) ω * Y (s n k) ω * (X (s n (k + 1)) ω - X (s n k) ω) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hω, hω]
    ring
  rw [h4]
  ring

end WeightedSums

end Kallenberg.Internal.Semimartingales
