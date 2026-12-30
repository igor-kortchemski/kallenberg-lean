/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Internal.Semimartingales.CovariationJumps
public import Kallenberg.Internal.Semimartingales.DensityProcessExistence
public import Kallenberg.Internal.Semimartingales.GirsanovTheorem

/-! # Semimartingales are preserved under a change of measure (Corollary 20.11)

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.ChangeOfMeasure`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

section KeepSem

variable {Ω : Type*} {m : MeasurableSpace Ω} {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- [kallenberg2021], Corollary 20.11 (Jacod): if `Q ≪ P` on `𝓕 t` for every `t > 0`, then every
semi-martingale for `P` is a semi-martingale for `Q`, with the same filtration. -/
theorem isSemimartingale_of_forall_measure_eq_zero (h𝓕 : 𝓕.IsCompleteFor P)
    (hQP : ∀ t : ℝ≥0, 0 < t → ∀ A : Set Ω, MeasurableSet[𝓕 t] A → P A = 0 → Q A = 0) {X : ℝ≥0 → Ω → ℝ}
    (hX : IsSemimartingale 𝓕 P X) : IsSemimartingale 𝓕 Q X := by
  have hQPabs : Q ≪ P := absolutelyContinuous_of_isCompleteFor h𝓕 hQP
  obtain ⟨⟨Z, hZdens, hZcad, hZnn⟩, -⟩ :=
    exists_isDensityProcess_and_unique (isCompleteOnFiniteHorizons_of_isCompleteFor h𝓕) hQP
  have hZloc : IsLocalMartingale 𝓕 P Z :=
    isLocalMartingale_of_martingale (martingale_and_integral_eq_one_of_isDensityProcess hZdens).1
  have hZsem : IsSemimartingale 𝓕 P Z :=
    (isSemimartingale_of_isLocalMartingale_and_linear h𝓕).1 Z hZloc hZdens.isCadlag
  obtain ⟨M, A, hdec, hMjump, -⟩ := exists_isSemimartingaleDecomposition_abs_pathJump_le h𝓕 hX one_pos
  have hMsem : IsSemimartingale 𝓕 P M :=
    (isSemimartingale_of_isLocalMartingale_and_linear h𝓕).1 M hdec.isLocalMartingale hdec.isCadlag_martingale
  obtain ⟨⟨C, hC⟩, -, hCprops⟩ := exists_isOptionalCovariation_and_unique h𝓕 hMsem hZsem
  have hCjump : ∀ᵐ ω ∂P, ∀ t, pathJump (fun s ↦ C s ω) t =
      pathJump (fun s ↦ M s ω) t * pathJump (fun s ↦ Z s ω) t :=
    ae_pathJump_optionalCovariation h𝓕 hC
  obtain ⟨ρ, hρ, -⟩ := hZloc.exists_localizing
  have hCint : HasLocallyIntegrableVariation 𝓕 P C := by
    refine hasLocallyIntegrableVariation_of_abs_pathJump_le h𝓕 (hCprops C hC).1 (hCprops C hC).2.1
      (hCprops C hC).2.2.2 hZloc hZdens.isCadlag hρ (C := fun _ ↦ 1) ?_
    filter_upwards [hMjump, hCjump] with ω hMω hCω n t _ _
    rw [hCω t, abs_mul]
    calc |pathJump (fun s ↦ M s ω) t| * |pathJump (fun s ↦ Z s ω) t|
        ≤ 1 * |pathJump (fun s ↦ Z s ω) t| :=
          mul_le_mul_of_nonneg_right (hMω t) (abs_nonneg _)
      _ ≤ 1 * (1 + |pathJump (fun s ↦ Z s ω) t|) := by
          simp only [one_mul]
          linarith [abs_nonneg (pathJump (fun s ↦ Z s ω) t)]
  obtain ⟨hDex, hDall⟩ :=
    isLocalMartingale_sub_integral_of_isDensityProcess h𝓕 hZdens hdec.isLocalMartingale
      hdec.isCadlag_martingale hC hCint
  obtain ⟨D, hD⟩ := hDex
  let G : ℝ≥0 → Ω → ℝ := finiteVariationIntegral (fun s ω ↦ (leftLimProcess Z s ω)⁻¹) D
  let Mtilde : ℝ≥0 → Ω → ℝ := fun t ω ↦ M t ω - G t ω
  obtain ⟨hMtilde_loc, hMtilde_cadQ⟩ := hDall D hD
  have hG_eq_M : G = fun t ω ↦ M t ω - Mtilde t ω := by
    funext t ω
    simp only [Mtilde]
    ring
  have hM_ad : Adapted 𝓕 M := fun t ↦ (hdec.isLocalMartingale.stronglyAdapted t).measurable
  have hG_ad : Adapted 𝓕 G := by
    rw [hG_eq_M]
    exact fun t ↦ (hM_ad t).sub ((hMtilde_loc.stronglyAdapted t).measurable)
  have hĀ_ad : Adapted 𝓕 (fun t ω ↦ G t ω + A t ω) :=
    fun t ↦ (hG_ad t).add (hdec.adapted_variation t)
  have hM_cadQ : ∀ᵐ ω ∂Q, IsCadlag fun t ↦ M t ω :=
    hQPabs.ae_le hdec.isCadlag_martingale
  have hG_cadQ : ∀ᵐ ω ∂Q, IsCadlag fun t ↦ G t ω := by
    filter_upwards [hM_cadQ, hMtilde_cadQ] with ω h1 h2
    have hfun : (fun t ↦ G t ω) = fun t ↦ M t ω - Mtilde t ω :=
      funext fun t ↦ congrFun (congrFun hG_eq_M t) ω
    rw [hfun]
    exact h1.continuous_comp₂ h2 continuous_sub
  have hA_cadQ : ∀ᵐ ω ∂Q, IsCadlag fun t ↦ A t ω :=
    hQPabs.ae_le hdec.isCadlag_variation
  have hĀ_cadQ : ∀ᵐ ω ∂Q, IsCadlag fun t ↦ G t ω + A t ω := by
    filter_upwards [hG_cadQ, hA_cadQ] with ω h1 h2
    exact h1.continuous_comp₂ h2 continuous_add
  have hzeroĀ : ∀ᵐ ω ∂Q, (fun t ω ↦ G t ω + A t ω) 0 ω = 0 := by
    filter_upwards [hQPabs.ae_le hdec.zero_variation] with ω hA0
    show G 0 ω + A 0 ω = 0
    rw [show G 0 ω = 0 from pathIntegral_zero_time _ _, hA0, add_zero]
  obtain ⟨V', hV', hVV'⟩ := (isLocallyBoundedPredictable_leftLimProcess h𝓕
    (fun t ↦ (hZdens.stronglyAdapted t).measurable) hZdens.isCadlag).isPredictableProcess
  have hDlin : ∀ᵐ ω ∂Q, ∀ t : ℝ≥0,
      ∫⁻ s in Set.Ioc 0 t, ‖(leftLimProcess Z s ω)⁻¹‖ₑ ∂pathVariationMeasure (fun s ↦ D s ω) < ∞ :=
    (ae_exists_pos_le_of_isDensityProcess h𝓕 hZdens).2 D hD.isCadlag_compensator
      hD.hasLocallyIntegrableVariation.hasLocallyFiniteVariation
  have hDvarQ : ∀ᵐ ω ∂Q, LocallyBoundedVariationOn (fun t ↦ D t ω) Set.univ :=
    hQPabs.ae_le hD.hasLocallyIntegrableVariation.hasLocallyFiniteVariation
  have hDcadQ : ∀ᵐ ω ∂Q, IsCadlag fun t ↦ D t ω :=
    hQPabs.ae_le hD.isCadlag_compensator
  have hVV'Q : ∀ᵐ ω ∂Q, ∀ s, leftLimProcess Z s ω = V' s ω :=
    hQPabs.ae_le hVV'
  have hGvarQ : ∀ᵐ ω ∂Q, LocallyBoundedVariationOn (fun t ↦ G t ω) Set.univ := by
    filter_upwards [hDlin, hDvarQ, hDcadQ, hVV'Q] with ω h1 h2 h3 h4
    have hm : Measurable fun s ↦ (leftLimProcess Z s ω)⁻¹ := by
      rw [show (fun s ↦ (leftLimProcess Z s ω)⁻¹) = fun s ↦ (V' s ω)⁻¹ from
        funext fun s ↦ by rw [h4 s]]
      exact (measurable_section_of_isStronglyProgressive hV'.isStronglyProgressive ω).inv
    have hi (t : ℝ≥0) : IntegrableOn (fun s ↦ (leftLimProcess Z s ω)⁻¹) (Set.Ioc 0 t)
        (pathVariationMeasure (fun s ↦ D s ω)) :=
      integrableOn_of_lintegral_lt_top hm (h1 t)
    exact locallyBoundedVariationOn_pathIntegral h2 h3.isRightContinuous hi
  have hAvarQ : ∀ᵐ ω ∂Q, LocallyBoundedVariationOn (fun t ↦ A t ω) Set.univ :=
    hQPabs.ae_le hdec.hasLocallyFiniteVariation
  have hĀvarQ : ∀ᵐ ω ∂Q, LocallyBoundedVariationOn (fun t ↦ G t ω + A t ω) Set.univ := by
    filter_upwards [hGvarQ, hAvarQ] with ω h1 h2
    exact locallyBoundedVariationOn_add h1 h2
  have hind : Indistinguishable Q X fun t ω ↦ Mtilde t ω + (G t ω + A t ω) := by
    filter_upwards [hQPabs.ae_le hdec.indistinguishable] with ω hω t
    rw [hω t]
    simp only [Mtilde]
    ring
  exact ⟨Mtilde, fun t ω ↦ G t ω + A t ω,
    { adapted := hdec.adapted
      isLocalMartingale := hMtilde_loc
      isCadlag_martingale := hMtilde_cadQ
      adapted_variation := hĀ_ad
      isCadlag_variation := hĀ_cadQ
      zero_variation := hzeroĀ
      hasLocallyFiniteVariation := hĀvarQ
      indistinguishable := hind }⟩

end KeepSem

end Kallenberg.Internal.Semimartingales
