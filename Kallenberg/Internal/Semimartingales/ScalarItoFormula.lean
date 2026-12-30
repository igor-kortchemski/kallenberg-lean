/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Internal.Semimartingales.ItoFormulaJumps
public import Kallenberg.Internal.Semimartingales.PathJumps

/-! # Itô's formula with jumps, one dimension

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.SubstitutionRule`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

/-- A one-coordinate cadlag path is cadlag as a path in `Fin 1 → ℝ`. -/
private lemma isCadlag_pi_one {x : ℝ≥0 → ℝ} (hx : IsCadlag x) :
    IsCadlag fun t : ℝ≥0 => fun _ : Fin 1 => x t := by
  refine ⟨fun t => tendsto_pi_nhds.2 fun i => ?_, fun t => ?_⟩
  · rw [Fin.eq_zero i]
    exact hx.isRightContinuous t
  · refine ⟨fun (_ : Fin 1) => Function.leftLim x t, tendsto_pi_nhds.2 fun _ => ?_⟩
    exact hx.tendsto_nhdsLT_leftLim t

/-- The left-limit process of a one-coordinate cadlag process is the constant vector of the scalar
left limits. -/
private lemma leftLimProcess_pi_one {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hX : IsCadlag fun t => X t ω) (t : ℝ≥0) :
    leftLimProcess (fun s ω (_ : Fin 1) => X s ω) t ω = fun _ : Fin 1 => leftLimProcess X t ω := by
  funext i
  fin_cases i
  change (Function.leftLim (fun r : ℝ≥0 => fun _ : Fin 1 => X r ω) t) 0 =
    Function.leftLim (fun r : ℝ≥0 => X r ω) t
  exact leftLim_apply_of_isCadlag (isCadlag_pi_one hX) 0 t

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- [kallenberg2021], Theorem 20.7, the case `d = 1`:
`f (X_t) = f (X_0) + ∫_0^t f' (X_-) dX + (1/2) ∫_0^t f'' (X_-) d[X]^c + ∑_{s ≤ t} (Δf (X_s) - f' (X_{s-}) ΔX_s)`.
-/
theorem ito_formula_real_of_isSemimartingale (h𝓕 : 𝓕.IsCompleteFor P) {X I Q : ℝ≥0 → Ω → ℝ} {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hI : IsPredictableIntegral 𝓕 P X (fun t ω ↦ deriv f (leftLimProcess X t ω)) I) (hQ : IsOptionalCovariation 𝓕 P X X Q) :
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0, Summable fun s : Set.Iic t ↦ |f (X s ω) - f (leftLimProcess X s ω) -
      deriv f (leftLimProcess X s ω) * pathJump (fun r ↦ X r ω) (s : ℝ≥0)|) ∧
      Indistinguishable P (fun t ω ↦ f (X t ω)) fun t ω ↦ f (X 0 ω) + I t ω +
        1 / 2 * finiteVariationIntegral (fun s ω ↦ deriv (deriv f) (leftLimProcess X s ω)) (finiteVariationContinuousPart Q) t ω +
        ∑' s : Set.Iic t, (f (X s ω) - f (leftLimProcess X s ω) -
          deriv f (leftLimProcess X s ω) * pathJump (fun r ↦ X r ω) (s : ℝ≥0)) := by
  classical
  let Xv : ℝ≥0 → Ω → Fin 1 → ℝ := fun t ω _ => X t ω
  let F : (Fin 1 → ℝ) → ℝ := fun y => f (y 0)
  let Ifam : Fin 1 → ℝ≥0 → Ω → ℝ := fun _ => I
  let C : Fin 1 → Fin 1 → ℝ≥0 → Ω → ℝ := fun _ _ => Q
  obtain ⟨M, A, I', hdec, -, -⟩ := hI.2
  have hXsm : IsSemimartingale 𝓕 P X := ⟨M, A, hdec⟩
  have hXad : Adapted 𝓕 X := hdec.adapted
  have hXcad : ∀ᵐ ω ∂P, IsCadlag fun t => X t ω := by
    filter_upwards [hdec.isCadlag_martingale, hdec.isCadlag_variation, hdec.indistinguishable]
      with ω hM hA hXind
    rw [show (fun t => X t ω) = (fun t => M t ω) + fun t => A t ω from funext hXind]
    exact hM.add hA
  have hF : ContDiff ℝ 2 F :=
    hf.comp (contDiff_apply ℝ (fun _ : Fin 1 => ℝ) (0 : Fin 1))
  have hpartial : ∀ y : Fin 1 → ℝ, partialDeriv 0 F y = deriv f (y 0) := by
    intro y
    have hFdiff : DifferentiableAt ℝ F y := (hF.differentiable (by simp)) y
    rw [(partialDeriv_spec (f := F)).1 y 0 hFdiff]
    have hfun : (fun h : ℝ => F (Function.update y 0 h)) = f := by
      funext h
      simp [F, Function.update]
    rw [hfun]
  have hpartial2 : ∀ y : Fin 1 → ℝ,
      partialDeriv 0 (partialDeriv 0 F) y = deriv (deriv f) (y 0) := by
    intro y
    have hfun : partialDeriv 0 F = fun z : Fin 1 → ℝ => deriv f (z 0) := funext hpartial
    rw [hfun]
    have hproj : DifferentiableAt ℝ (fun z : Fin 1 → ℝ => z 0) y :=
      ((contDiff_apply ℝ (n := 2) (fun _ : Fin 1 => ℝ) (0 : Fin 1)).differentiable (by simp)) y
    have hGdiff : DifferentiableAt ℝ (fun z : Fin 1 → ℝ => deriv f (z 0)) y :=
      (hf.differentiable_deriv_two.differentiableAt).comp y hproj
    rw [(partialDeriv_spec (f := fun z : Fin 1 → ℝ => deriv f (z 0))).1 y 0 hGdiff]
    have hcomp : (fun h : ℝ => deriv f ((Function.update y 0 h) 0)) = deriv f := by
      funext h
      simp [Function.update]
    rw [hcomp]
  have hXv_sm : IsVectorSemimartingale 𝓕 P Xv := by
    intro i
    fin_cases i
    simpa [Xv] using hXsm
  have hXv_ad : ∀ i : Fin 1, Adapted 𝓕 fun t ω => Xv t ω i := by
    intro i
    fin_cases i
    simpa [Xv] using hXad
  have hXv_cad : ∀ᵐ ω ∂P, IsCadlag fun t => Xv t ω := by
    filter_upwards [hXcad] with ω hω
    simpa [Xv] using isCadlag_pi_one hω
  have hleft : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      leftLimProcess Xv t ω = fun _ : Fin 1 => leftLimProcess X t ω := by
    filter_upwards [hXcad] with ω hω t
    exact leftLimProcess_pi_one hω t
  have hV'_lbp : IsLocallyBoundedPredictable 𝓕 P
      (fun t ω => partialDeriv 0 F (leftLimProcess Xv t ω)) :=
    isLocallyBoundedPredictable_comp_leftLimProcess h𝓕 hXv_ad hXv_cad
      (continuous_partialDeriv 0 (hF.of_le (by norm_num)))
  have hV_eq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t →
      deriv f (leftLimProcess X t ω) = partialDeriv 0 F (leftLimProcess Xv t ω) := by
    filter_upwards [hleft] with ω hω t _
    rw [hω t, hpartial]
  have hI0 : IsPredictableIntegral 𝓕 P (fun t ω => Xv t ω 0)
      (fun t ω => partialDeriv 0 F (leftLimProcess Xv t ω)) I := by
    refine IsPredictableIntegral.congr h𝓕 hI ?_ hV'_lbp.isPredictableProcess hV_eq ?_
    · filter_upwards with ω t
      simp [Xv]
    · exact Indistinguishable.refl P I
  have hIv : ∀ i : Fin 1, IsPredictableIntegral 𝓕 P (fun t ω => Xv t ω i)
      (fun t ω => partialDeriv i F (leftLimProcess Xv t ω)) (Ifam i) := by
    intro i
    fin_cases i
    simpa [Ifam] using hI0
  have hCv : ∀ i j : Fin 1, IsOptionalCovariation 𝓕 P (fun t ω => Xv t ω i)
      (fun t ω => Xv t ω j) (C i j) := by
    intro i j
    fin_cases i
    fin_cases j
    simpa [Xv, C] using hQ
  have hmain := ito_formula_of_isSemimartingale h𝓕 hXv_sm hF hIv hCv
  have hcomp := isSemimartingale_comp h𝓕 hXv_sm hF
  have hsumm_target : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      Summable fun s : Set.Iic t ↦ |f (X s ω) - f (leftLimProcess X s ω) -
        deriv f (leftLimProcess X s ω) * pathJump (fun r ↦ X r ω) (s : ℝ≥0)| := by
    filter_upwards [hleft, hcomp.2.2] with ω hωleft hωsumm t
    refine Summable.congr (hωsumm t) ?_
    intro s
    rw [Fin.sum_univ_one, hωleft (s : ℝ≥0)]
    simp [F, Xv, hpartial]
  have hL : Indistinguishable P (fun t ω => f (X t ω)) (fun t ω => F (Xv t ω)) := by
    filter_upwards with ω t
    simp [F, Xv]
  have hRHS : Indistinguishable P
      (fun t ω => F (Xv 0 ω) + ∑ i : Fin 1, Ifam i t ω +
        1 / 2 * ∑ i : Fin 1, ∑ j : Fin 1,
          finiteVariationIntegral (fun s ω => partialDeriv i (partialDeriv j F) (leftLimProcess Xv s ω))
            (finiteVariationContinuousPart (C i j)) t ω +
        ∑' s : Set.Iic t, (F (Xv s ω) - F (leftLimProcess Xv s ω) -
          ∑ i : Fin 1, partialDeriv i F (leftLimProcess Xv s ω) *
            pathJump (fun r => Xv r ω i) (s : ℝ≥0)))
      (fun t ω => f (X 0 ω) + I t ω +
        1 / 2 * finiteVariationIntegral (fun s ω => deriv (deriv f) (leftLimProcess X s ω))
          (finiteVariationContinuousPart Q) t ω +
        ∑' s : Set.Iic t, (f (X s ω) - f (leftLimProcess X s ω) -
          deriv f (leftLimProcess X s ω) * pathJump (fun r => X r ω) (s : ℝ≥0))) := by
    filter_upwards [hleft] with ω hωleft t
    simp only [Fin.sum_univ_one]
    have hFVfun : (fun s : ℝ≥0 => partialDeriv 0 (partialDeriv 0 F) (leftLimProcess Xv s ω)) =
        fun s : ℝ≥0 => deriv (deriv f) (leftLimProcess X s ω) := by
      funext s
      rw [hωleft s]
      simpa using hpartial2 (fun _ : Fin 1 => leftLimProcess X s ω)
    have hFV : finiteVariationIntegral
        (fun s ω => partialDeriv 0 (partialDeriv 0 F) (leftLimProcess Xv s ω))
        (finiteVariationContinuousPart (C 0 0)) t ω =
        finiteVariationIntegral (fun s ω => deriv (deriv f) (leftLimProcess X s ω))
          (finiteVariationContinuousPart Q) t ω := by
      simp only [finiteVariationIntegral]
      rw [hFVfun]
    have htsum : (∑' s : Set.Iic t, (F (Xv s ω) - F (leftLimProcess Xv s ω) -
          partialDeriv 0 F (leftLimProcess Xv s ω) * pathJump (fun r => Xv r ω 0) (s : ℝ≥0))) =
        ∑' s : Set.Iic t, (f (X s ω) - f (leftLimProcess X s ω) -
          deriv f (leftLimProcess X s ω) * pathJump (fun r => X r ω) (s : ℝ≥0)) := by
      apply tsum_congr
      intro s
      rw [hωleft (s : ℝ≥0)]
      simp [F, Xv, hpartial]
    rw [hFV, htsum]
  have hformula : Indistinguishable P (fun t ω ↦ f (X t ω)) fun t ω ↦ f (X 0 ω) + I t ω +
        1 / 2 * finiteVariationIntegral (fun s ω ↦ deriv (deriv f) (leftLimProcess X s ω)) (finiteVariationContinuousPart Q) t ω +
        ∑' s : Set.Iic t, (f (X s ω) - f (leftLimProcess X s ω) -
          deriv f (leftLimProcess X s ω) * pathJump (fun r ↦ X r ω) (s : ℝ≥0)) :=
    hL.trans (hmain.trans hRHS)
  exact ⟨hsumm_target, hformula⟩

end Kallenberg.Internal.Semimartingales
