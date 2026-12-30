/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.ZeroIntegrator
public import Kallenberg.Internal.StochasticCalculus.QuadraticVariationLinearity

/-! # Integral and covariation algebra -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.BrownianCalculus

open Kallenberg.Internal.StochasticCalculus

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- A strongly progressive process with everywhere continuous paths belongs to `L(M)`. -/
theorem isMartingaleIntegrand_of_continuous_paths [IsProbabilityMeasure P] [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {M V : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M)
    (hV : IsStronglyProgressive 𝓕 V) (hVc : ∀ ω, Continuous fun t ↦ V t ω) :
    IsMartingaleIntegrand 𝓕 P M V :=
  Kallenberg.Internal.StochasticCalculus.isMartingaleIntegrand_of_bounded h𝓕 hM hV
    (.of_forall fun ω t ↦ Kallenberg.Internal.StochasticCalculus.exists_abs_le_of_continuous (hVc ω) t)

/-- A stochastic integral with a strongly progressive integrand and an indistinguishable integrand
is a semi-martingale integral for the latter. -/
theorem isSemimartingaleIntegral_of_isStochasticIntegral_of_indistinguishable
    [IsProbabilityMeasure P] [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    {M V V' K : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M)
    (hK : IsStochasticIntegral 𝓕 P M V' K) (hV : Indistinguishable P V V')
    (hV' : IsStronglyProgressive 𝓕 V') :
    IsSemimartingaleIntegral 𝓕 P M V K := by
  have hdec : IsContinuousSemimartingaleDecomposition 𝓕 P M M (fun _ _ ↦ (0 : ℝ)) :=
    isContinuousSemimartingaleDecomposition_self hM
  have hV'var : IsVariationIntegrand 𝓕 P (fun _ _ ↦ (0 : ℝ)) V' :=
    isVariationIntegrand_zero_of_stronglyProgressive hV'
  have hvv : ∀ᵐ ω ∂P, ∀ᵐ s ∂integratorMeasure 𝓕 P M (fun _ _ ↦ (0 : ℝ)) ω, V s ω = V' s ω := by
    filter_upwards [hV] with ω hω
    exact ae_of_all _ fun s ↦ hω s
  have hiff := Kallenberg.Internal.StochasticCalculus.isSemimartingaleIntegral_iff_of_decomposition h𝓕 hdec hK
    hV'var hvv (Y := K)
  refine hiff.mpr ?_
  filter_upwards with ω t
  simp [Kallenberg.Internal.StochasticCalculus.finiteVariationIntegral_zero_right]

/-- A continuous integrand is integrable against the variation measure of a path of locally finite
variation on every interval `(0, t]`. -/
theorem integrableOn_pathVariationMeasure_of_continuous_of_rightContinuous {x v : ℝ≥0 → ℝ}
    (hx : LocallyBoundedVariationOn x Set.univ) (hrc : IsRightContinuous x)
    (hv : Continuous v) (t : ℝ≥0) :
    IntegrableOn v (Set.Ioc 0 t) (pathVariationMeasure x) := by
  obtain ⟨C, hC⟩ := exists_abs_le_of_continuous hv t
  refine IntegrableOn.of_bound (pathVariationMeasure_Ioc_lt_top hx hrc t) ?_ (max C 0) ?_
  · exact (hv.measurable.aestronglyMeasurable).restrict
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_eq_abs]
    exact (hC s hs.2).trans (le_max_left C 0)

/-- A continuous function is integrable on `(0, t]` for the variation measure of a continuous path
of locally finite variation. -/
theorem integrableOn_pathVariationMeasure_of_continuous_of_locallyBoundedVariation {x v : ℝ≥0 → ℝ} {t : ℝ≥0}
    (hx : LocallyBoundedVariationOn x Set.univ) (hxc : Continuous x) (hvc : Continuous v) :
    IntegrableOn v (Set.Ioc 0 t) (pathVariationMeasure x) := integrableOn_pathVariationMeasure_of_continuous_of_rightContinuous
  hx hxc.isRightContinuous hvc t

/-- A finite-variation integral depends only on the values of the integrand. -/
theorem finiteVariationIntegral_congr_fun {V W C : ℝ≥0 → Ω → ℝ}
    (hVW : ∀ t ω, V t ω = W t ω) :
    Indistinguishable P (finiteVariationIntegral V C) (finiteVariationIntegral W C) := by
  filter_upwards with ω t
  simp only [finiteVariationIntegral]
  exact Kallenberg.Internal.StochasticCalculus.pathIntegral_congr (fun s ↦ C s ω) (fun s _ _ ↦ hVW s ω)

/-- The finite-variation integral is additive in the integrand when the integrands are continuous
along the path. -/
theorem finiteVariationIntegral_add_of_isCovariation {X Y C V W : ℝ≥0 → Ω → ℝ}
    (hC : IsCovariation 𝓕 P X Y C) (hVc : ∀ᵐ ω ∂P, Continuous fun t ↦ V t ω)
    (hWc : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω) :
    Indistinguishable P (fun t ω ↦ finiteVariationIntegral V C t ω + finiteVariationIntegral W C t ω)
      (finiteVariationIntegral (fun t ω ↦ V t ω + W t ω) C) := by
  filter_upwards [hC.continuous, hC.hasLocallyFiniteVariation, hVc, hWc] with
    ω hCc hCvar hVcω hWcω t
  simp only [finiteVariationIntegral]
  exact (Kallenberg.Internal.StochasticCalculus.pathIntegral_add hCvar hCc.isRightContinuous
    (integrableOn_pathVariationMeasure_of_continuous_of_rightContinuous hCvar hCc.isRightContinuous hVcω t)
    (integrableOn_pathVariationMeasure_of_continuous_of_rightContinuous hCvar hCc.isRightContinuous hWcω t)).symm

/-- The covariation is bilinear over `ℝ`. -/
theorem isCovariation_bilinear [IsProbabilityMeasure P] [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {M₁ M₂ N₁ N₂ V₁₁ V₁₂ V₂₁ V₂₂ : ℝ≥0 → Ω → ℝ}
    (hM₁ : IsContinuousLocalMartingale 𝓕 P M₁) (hM₂ : IsContinuousLocalMartingale 𝓕 P M₂)
    (hN₁ : IsContinuousLocalMartingale 𝓕 P N₁) (hN₂ : IsContinuousLocalMartingale 𝓕 P N₂)
    (h₁₁ : IsCovariation 𝓕 P M₁ N₁ V₁₁) (h₁₂ : IsCovariation 𝓕 P M₁ N₂ V₁₂)
    (h₂₁ : IsCovariation 𝓕 P M₂ N₁ V₂₁) (h₂₂ : IsCovariation 𝓕 P M₂ N₂ V₂₂)
    (a b c d : ℝ) :
    IsCovariation 𝓕 P (fun t ω ↦ a * M₁ t ω + b * M₂ t ω) (fun t ω ↦ c * N₁ t ω + d * N₂ t ω)
      (fun t ω ↦ (a * c) * V₁₁ t ω + (a * d) * V₁₂ t ω + (b * c) * V₂₁ t ω + (b * d) * V₂₂ t ω) := by
  have hM₁' := Kallenberg.Internal.StochasticCalculus.isCovariation_linear_right h𝓕 hM₁ hN₁ hN₂ h₁₁ h₁₂ c d
  have hM₂' := Kallenberg.Internal.StochasticCalculus.isCovariation_linear_right h𝓕 hM₂ hN₁ hN₂ h₂₁ h₂₂ c d
  have hNcomb : IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ c * N₁ t ω + d * N₂ t ω) :=
    Kallenberg.Internal.StochasticCalculus.IsContinuousLocalMartingale.add h𝓕
      (Kallenberg.Internal.StochasticCalculus.IsContinuousLocalMartingale.const_mul hN₁ c)
      (Kallenberg.Internal.StochasticCalculus.IsContinuousLocalMartingale.const_mul hN₂ d)
  have h := Kallenberg.Internal.StochasticCalculus.isCovariation_linear h𝓕 hM₁ hM₂ hNcomb hM₁' hM₂' a b
  refine Kallenberg.Internal.StochasticCalculus.IsCovariation.congr h𝓕 h (Indistinguishable.refl P _)
    (Indistinguishable.refl P _) ?_
  filter_upwards with ω t
  ring

/-- A covariation whose process is a finite-variation integral against the zero process is `0`. -/
theorem isCovariation_congr_finiteVariationIntegral_zero (h𝓕 : 𝓕.IsCompleteFor P)
    {M N V : ℝ≥0 → Ω → ℝ}
    (hC : IsCovariation 𝓕 P M N (finiteVariationIntegral V (fun _ _ ↦ (0 : ℝ)))) :
    IsCovariation 𝓕 P M N (fun _ _ ↦ (0 : ℝ)) :=
  Kallenberg.Internal.StochasticCalculus.IsCovariation.congr h𝓕 hC (Indistinguishable.refl P _)
    (Indistinguishable.refl P _)
    (ae_of_all P fun ω t ↦ Kallenberg.Internal.StochasticCalculus.finiteVariationIntegral_zero_right V t ω)

/-- A strongly progressive process with almost surely continuous paths belongs to `L(A)` when `A`
has locally finite variation. -/
theorem isVariationIntegrand_of_continuous {A V : ℝ≥0 → Ω → ℝ}
    (hAcont : ∀ᵐ ω ∂P, Continuous fun t ↦ A t ω)
    (hAvar : HasLocallyFiniteVariation P A)
    (hVprog : IsStronglyProgressive 𝓕 V)
    (hVcont : ∀ᵐ ω ∂P, Continuous fun t ↦ V t ω) :
    IsVariationIntegrand 𝓕 P A V := by
  refine ⟨hVprog, ?_⟩
  filter_upwards [hAcont, hAvar, hVcont] with ω hAc hAv hVc
  intro t
  obtain ⟨C, hC⟩ := exists_abs_le_of_continuous hVc t
  let C' : ℝ := max C 0
  have hC' : 0 ≤ C' := le_max_right C 0
  let K : ℝ≥0∞ := ENNReal.ofReal C'
  have hK : K < ∞ := ENNReal.ofReal_lt_top
  have hrc : IsRightContinuous fun s ↦ A s ω := hAc.isRightContinuous
  have hmeasure : pathVariationMeasure (fun s ↦ A s ω) (Set.Ioc 0 t) < ∞ :=
    pathVariationMeasure_Ioc_lt_top hAv hrc t
  have hbound : ∀ s ∈ Set.Ioc 0 t, ‖V s ω‖ₑ ≤ K := by
    intro s hs
    have hVs : |V s ω| ≤ C' := (hC s hs.2).trans (le_max_left C 0)
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal hVs
  calc ∫⁻ s in Set.Ioc 0 t, ‖V s ω‖ₑ ∂pathVariationMeasure (fun s ↦ A s ω)
      ≤ ∫⁻ s in Set.Ioc 0 t, K ∂pathVariationMeasure (fun s ↦ A s ω) :=
        setLIntegral_mono measurable_const hbound
    _ = K * pathVariationMeasure (fun s ↦ A s ω) (Set.Ioc 0 t) := setLIntegral_const _ _
    _ < ∞ := ENNReal.mul_lt_top hK hmeasure

/-! ### Path integrals against continuous paths of locally finite variation -/

/-- A version of a semimartingale integral with respect to a continuous local martingale is a
continuous local martingale and starts at `0` almost surely. -/
theorem isContinuousLocalMartingale_of_isSemimartingaleIntegral [IsProbabilityMeasure P] [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {M V J : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M)
    (hJ : IsSemimartingaleIntegral 𝓕 P M V J) :
    IsContinuousLocalMartingale 𝓕 P J ∧ ∀ᵐ ω ∂P, J 0 ω = 0 := by
  obtain ⟨M', A', V', I', hdec', hI', hVA', hVV', hJind⟩ := hJ
  let hMdec : IsContinuousSemimartingaleDecomposition 𝓕 P M M (fun _ _ ↦ (0 : ℝ)) :=
    isContinuousSemimartingaleDecomposition_self hM
  obtain ⟨hMM', h0A'⟩ := isContinuousSemimartingaleDecomposition_unique h𝓕 hMdec hdec'
  have hFVzero : Indistinguishable P (fun t ω ↦ finiteVariationIntegral V' A' t ω) (fun _ _ ↦ (0 : ℝ)) := by
    have h1 := (pathMeasure_congr_of_indistinguishable h0A').2.2 V'
    filter_upwards [h1] with ω hω t
    rw [← hω t]
    exact finiteVariationIntegral_zero_right V' t ω
  have hJI : Indistinguishable P J I' := by
    filter_upwards [hJind, hFVzero] with ω h1 h2 t
    rw [h1 t, h2 t]
    simp
  refine ⟨IsContinuousLocalMartingale.congr h𝓕 hI'.isContinuousLocalMartingale hJI.symm, ?_⟩
  filter_upwards [hI'.zero, hJI] with ω hz h
  rw [h 0, hz]

end Kallenberg.Internal.BrownianCalculus
