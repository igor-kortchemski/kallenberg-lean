/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.BrownianCalculus.DefinitionsMeasureChange
public import Kallenberg.Internal.BrownianCalculus.GirsanovIntegrals
public import Kallenberg.Internal.BrownianCalculus.PathAlgebra

/-! # Auxiliary results

The transformation commutes with stochastic integration, complete filtration.

Lemmas for the proofs of the statements of `Kallenberg.BrownianCalculus.Girsanov`.

For `Q`, the process `M` is a semi-martingale with martingale part `M̃ = M - Z⁻¹ · C` and drift
`Z⁻¹ · C`, where `C = [M, Z] = [M̃, Z̃]`. If `V` is in `L_Q(M̃)`, it is integrable for `|dC|` by the
inequality of Kunita and Watanabe for `Q`, hence for the drift, since `Z⁻¹` is locally bounded
almost surely for `Q`. The drift of `V · M` is then `V · (Z⁻¹ · C) = Z⁻¹ · (V · C)`, and `V · C` is
the covariation of `V · M` and `Z` for `Q`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.BrownianCalculus

open Kallenberg.Internal.StochasticCalculus

/-! ### One path -/

section Path

end Path

section Main

variable {Ω : Type*} {m : MeasurableSpace Ω} {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous] {Z : ℝ≥0 → Ω → ℝ}

/-! ### The integral of a process in `L_P(M)` -/

/-- [kallenberg2021], Proposition 19.21 (iii), for `V` in `L_P(M)`: let `M` be a continuous local
martingale for `P`, and `I = V · M`, `C = [M, Z]`, `D = [I, Z]`, all computed for `P`. Then
`(V · M)~ = V · M̃` almost surely for `Q`: the process `I - Z⁻¹ · D` is a version of the integral of
`V` with respect to `M - Z⁻¹ · C`, for `Q` and the filtration completed for `Q`. In particular `V`
is in `L_Q(M̃)`. -/
theorem isStochasticIntegral_girsanovTransform (h𝓕 : 𝓕.IsCompleteFor P) (hZ : IsLocalDensity 𝓕 P Q Z)
    (hZc : ∀ᵐ ω ∂P, Continuous fun t ↦ Z t ω) {M V I C D : ℝ≥0 → Ω → ℝ} (hI : IsStochasticIntegral 𝓕 P M V I)
    (hC : IsCovariation 𝓕 P M Z C) (hD : IsCovariation 𝓕 P I Z D) :
    IsStochasticIntegral (𝓕.completed Q) Q.completion (girsanovTransform M Z C) V (girsanovTransform I Z D) := by
  exact isStochasticIntegral_completed_girsanovTransform h𝓕 hZ hZc hI hC hD

/-! ### The integral of a process in `L_Q(M)` -/

/-- [kallenberg2021], Proposition 19.21 (i), for a continuous local martingale `M` for `P`: for `Q`
and the filtration completed for `Q`, its canonical decomposition is `M = M̃ + Z⁻¹ · C`, with
`C = [M, Z]`. -/
theorem isContinuousSemimartingaleDecomposition_completed_girsanovTransform (h𝓕 : 𝓕.IsCompleteFor P) (hZ : IsLocalDensity 𝓕 P Q Z)
    (hZc : ∀ᵐ ω ∂P, Continuous fun t ↦ Z t ω) {M C : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M) (hC : IsCovariation 𝓕 P M Z C) :
    IsContinuousSemimartingaleDecomposition (𝓕.completed Q) Q.completion M (girsanovTransform M Z C)
      (finiteVariationIntegral (fun s ω ↦ (Z s ω)⁻¹) C) := by
  have hMd := isContinuousSemimartingaleDecomposition_self hM
  have h := isContinuousSemimartingaleDecomposition_completed (isContinuousSemimartingaleDecomposition_of_isLocalDensity h𝓕 hZ hZc hMd hC)
  simp only [zero_add] at h
  exact h

/-- [kallenberg2021], proof of Proposition 19.21 (iii), the drift: if `V` is in `L_Q(M̃)`, then
almost surely for `Q`, for every `t`, `V` is integrable on `(0, t]` for the variation of `Z⁻¹ · C`,
and `V · (Z⁻¹ · C) = Z⁻¹ · (V · C)`, with `C = [M, Z]`. Nothing is assumed on `V` for `P`. -/
theorem ae_forall_integrableOn_and_finiteVariationIntegral_comm (h𝓕 : 𝓕.IsCompleteFor P) (hZ : IsLocalDensity 𝓕 P Q Z)
    (hZc : ∀ᵐ ω ∂P, Continuous fun t ↦ Z t ω) {M C V : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M) (hC : IsCovariation 𝓕 P M Z C)
    (hV : IsMartingaleIntegrand (𝓕.completed Q) Q.completion (girsanovTransform M Z C) V) :
    ∀ᵐ ω ∂Q, ∀ t : ℝ≥0,
      IntegrableOn (fun s ↦ V s ω) (Set.Ioc 0 t) (pathVariationMeasure fun s ↦ finiteVariationIntegral (fun s ω ↦ (Z s ω)⁻¹) C s ω) ∧
      finiteVariationIntegral V (finiteVariationIntegral (fun s ω ↦ (Z s ω)⁻¹) C) t ω =
        finiteVariationIntegral (fun s ω ↦ (Z s ω)⁻¹) (finiteVariationIntegral V C) t ω := by
  have hcomp := isRightContinuous_completed_and_isContinuousLocalMartingale_completed (Q := Q) (𝓕 := 𝓕)
  have nodeRightContinuous : (𝓕.completed Q).IsRightContinuous := hcomp.1
  have nodeProbability : IsProbabilityMeasure Q.completion := ⟨(Measure.completion_apply Q Set.univ).trans measure_univ⟩
  have hQP : Q ≪ P := (absolutelyContinuous_and_uniformIntegrable_of_isLocalDensity h𝓕 hZ).1
  have hZm : IsContinuousLocalMartingale 𝓕 P Z := ⟨isLocalMartingale_of_martingale (martingale_of_isLocalDensity hZ), hZc⟩
  obtain ⟨E, hE, -⟩ := exists_isCovariation h𝓕 hZm hZm
  have hMt := (isContinuousSemimartingaleDecomposition_completed_girsanovTransform h𝓕 hZ hZc hM hC).isContinuousLocalMartingale
  have hZt := (isContinuousSemimartingaleDecomposition_completed_girsanovTransform h𝓕 hZ hZc hZm hE).isContinuousLocalMartingale
  -- the inequality of Kunita and Watanabe for `Q`
  have hVC := isVariationIntegrand_covariation hcomp.2.1 hMt hZt hV (isCovariation_completed_girsanovTransform h𝓕 hZ hZc hM hZm hC hE hC)
  filter_upwards [hQP.ae_le hZc, hQP.ae_le hC.continuous, hQP.ae_le hC.hasLocallyFiniteVariation, ae_completion_iff.1 hVC.lt_top,
    ae_forall_iInf_pos_of_isLocalDensity h𝓕 hZ (hZc.mono fun _ h ↦ h.isRightContinuous),
    ae_forall_lintegral_inv_lt_top_of_isLocalDensity h𝓕 hZ hZc hC.continuous hC.hasLocallyFiniteVariation] with ω hZω hCcω hCω hVω hpos hinv t
  have hv (t : ℝ≥0) := integrableOn_of_lintegral_lt_top (measurable_section_of_isStronglyProgressive hV.isStronglyProgressive ω) (hVω t)
  have hz (t : ℝ≥0) := integrableOn_of_lintegral_lt_top hZω.measurable.inv (hinv t)
  have hvz := integrableOn_mul_inv_of_iInf_pos hZω.measurable (hpos t) (hv t)
  exact ⟨(integrableOn_pathVariationMeasure_pathIntegral_iff hCω hCcω.isRightContinuous hz _ t).2 hvz,
    pathIntegral_pathIntegral_comm hCω hCcω.isRightContinuous hv hz t hvz⟩

/-- [kallenberg2021], Proposition 19.21 (iii), "whenever either side exists": let `M` be a
continuous local martingale for `P`, and `C = [M, Z]`. For a progressive `V`, not assumed in
`L_P(M)`, `V` is in `L_Q(M)` iff it is in `L_Q(M̃)`. Then `(V · M)~ = V · M̃`, where `Y = V · M` and
`D = [Y, Z]` are now computed for `Q`, for which `M` and `Z` are semi-martingales. All notions for
`Q` are for the filtration completed for `Q`. -/
theorem isStochasticIntegral_girsanovTransform_of_isSemimartingaleIntegrand (h𝓕 : 𝓕.IsCompleteFor P) (hZ : IsLocalDensity 𝓕 P Q Z)
    (hZc : ∀ᵐ ω ∂P, Continuous fun t ↦ Z t ω) {M C : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M)
    (hC : IsCovariation 𝓕 P M Z C) (V : ℝ≥0 → Ω → ℝ) :
    (IsSemimartingaleIntegrand (𝓕.completed Q) Q.completion M V ↔
      IsMartingaleIntegrand (𝓕.completed Q) Q.completion (girsanovTransform M Z C) V) ∧
      (IsSemimartingaleIntegrand (𝓕.completed Q) Q.completion M V → ∀ Y D : ℝ≥0 → Ω → ℝ,
        IsSemimartingaleIntegral (𝓕.completed Q) Q.completion M V Y →
          IsSemimartingaleCovariation (𝓕.completed Q) Q.completion Y Z D →
            IsStochasticIntegral (𝓕.completed Q) Q.completion (girsanovTransform M Z C) V (girsanovTransform Y Z D)) := by
  have hcomp := isRightContinuous_completed_and_isContinuousLocalMartingale_completed (Q := Q) (𝓕 := 𝓕)
  have nodeRightContinuous : (𝓕.completed Q).IsRightContinuous := hcomp.1
  have nodeProbability : IsProbabilityMeasure Q.completion := ⟨(Measure.completion_apply Q Set.univ).trans measure_univ⟩
  have hZm : IsContinuousLocalMartingale 𝓕 P Z := ⟨isLocalMartingale_of_martingale (martingale_of_isLocalDensity hZ), hZc⟩
  obtain ⟨B, hB, -⟩ := exists_isCovariation h𝓕 hM hM
  obtain ⟨E, hE, -⟩ := exists_isCovariation h𝓕 hZm hZm
  have hMd := isContinuousSemimartingaleDecomposition_completed_girsanovTransform h𝓕 hZ hZc hM hC
  have hZd := isContinuousSemimartingaleDecomposition_completed_girsanovTransform h𝓕 hZ hZc hZm hE
  have hBt := isCovariation_completed_girsanovTransform h𝓕 hZ hZc hM hM hC hC hB
  have hCt := isCovariation_completed_girsanovTransform h𝓕 hZ hZc hM hZm hC hE hC
  have hdrift (hV : IsMartingaleIntegrand (𝓕.completed Q) Q.completion (girsanovTransform M Z C) V) :
      IsVariationIntegrand (𝓕.completed Q) Q.completion (finiteVariationIntegral (fun s ω ↦ (Z s ω)⁻¹) C) V := by
    refine ⟨hV.isStronglyProgressive, ae_completion_iff.2 ?_⟩
    filter_upwards [ae_forall_integrableOn_and_finiteVariationIntegral_comm h𝓕 hZ hZc hM hC hV] with ω h t
    exact (h t).1.2
  have hiff : IsSemimartingaleIntegrand (𝓕.completed Q) Q.completion M V ↔
      IsMartingaleIntegrand (𝓕.completed Q) Q.completion (girsanovTransform M Z C) V := by
    refine ⟨fun h ↦ ?_, fun h ↦ ⟨_, _, hMd, h, hdrift h⟩⟩
    have hprog : IsStronglyProgressive (𝓕.completed Q) V := by
      obtain ⟨_, _, -, h', -⟩ := h
      exact h'.isStronglyProgressive
    exact ((isSemimartingaleIntegrand_iff hcomp.2.1 hMd hBt hprog).1.1 h).1
  refine ⟨hiff, fun hVM Y D hY hD ↦ ?_⟩
  have hV := hiff.1 hVM
  obtain ⟨J, hJ, -⟩ := exists_isStochasticIntegral hcomp.2.1 hMd.isContinuousLocalMartingale hV
  have hYd := ((isSemimartingaleIntegral_iff hcomp.2.1 hMd hJ (hdrift hV)).2 Y).1 hY
  -- `[Y, Z] = V · C` for `Q`
  have hDC := isCovariation_unique hcomp.2.1 hJ.isContinuousLocalMartingale hZd.isContinuousLocalMartingale
    ((isSemimartingaleCovariation_iff hcomp.2.1 hYd hZd D).1 hD) (hJ.isCovariation _ C hZd.isContinuousLocalMartingale hCt)
  refine isStochasticIntegral_congr hcomp.2.1 hJ (Indistinguishable.refl _ _) (indistinguishable_completion_iff.2 ?_)
  filter_upwards [indistinguishable_completion_iff.1 hYd.indistinguishable, indistinguishable_completion_iff.1 hDC,
    ae_forall_integrableOn_and_finiteVariationIntegral_comm h𝓕 hZ hZc hM hC hV] with ω h1 h2 h3 t
  have h4 : finiteVariationIntegral (fun s ω ↦ (Z s ω)⁻¹) D t ω =
      finiteVariationIntegral (fun s ω ↦ (Z s ω)⁻¹) (finiteVariationIntegral V C) t ω :=
    congrArg (fun x ↦ pathIntegral (fun s ↦ (Z s ω)⁻¹) x t) (funext h2)
  have h5 : girsanovTransform Y Z D t ω = Y t ω - finiteVariationIntegral (fun s ω ↦ (Z s ω)⁻¹) D t ω := rfl
  have key {g y j a b c : ℝ} (e1 : g = y - b) (e2 : y = j + a) (e3 : b = c) (e4 : a = c) : j = g := by
    rw [e1, e2, e3, e4, add_sub_cancel_right]
  exact key h5 (h1 t) h4 (h3 t).2

end Main

end Kallenberg.Internal.BrownianCalculus
